import Paths

/-!
Finite weighted hosts and the two local estimates used for propagation.
The neighbour law is evaluated as a sum over vertices, so repeated ratios
are automatically counted with their full mass.
-/

noncomputable section
open Finset
namespace TreeInequalities

def mark (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem mark_yes {P : Prop} (h : P) : mark P = 1 := by simp [mark, h]
theorem mark_no {P : Prop} (h : ¬ P) : mark P = 0 := by simp [mark, h]
theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

structure Host (α : Type*) [Fintype α] where
  π : α → ℝ
  W : α → α → ℝ
  mass_pos : ∀ x, 0 < π x
  mass_sum : ∑ x, π x = 1
  weight_nn : ∀ x y, 0 ≤ W x y
  weight_le : ∀ x y, W x y ≤ 1
  symm : ∀ x y, W x y = W y x

namespace Host
variable {α : Type*} [Fintype α] (G : Host α)

def d (x : α) := ∑ y, G.W x y * G.π y
def p (x y : α) := G.W x y * G.π y / G.d x
def ratio (x y : α) := G.d y / G.d x
/-- We write the positive edge count as E = e + 1. -/
def nu (e : ℕ) (x : α) := G.π x * G.d x ^ (e + 1)
def avg (x : α) (f : ℝ → ℝ) := ∑ y, G.p x y * f (G.ratio x y)

theorem d_nn (x : α) : 0 ≤ G.d x :=
  sum_nonneg fun y _ => mul_nonneg (G.weight_nn x y) (G.mass_pos y).le

theorem p_nn (x y : α) : 0 ≤ G.p x y :=
  div_nonneg (mul_nonneg (G.weight_nn x y) (G.mass_pos y).le) (G.d_nn x)

theorem nu_nn (e : ℕ) (x : α) : 0 ≤ G.nu e x :=
  mul_nonneg (G.mass_pos x).le (pow_nonneg (G.d_nn x) _)

theorem avg_nn (x : α) {f : ℝ → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ G.avg x f :=
  sum_nonneg fun y _ => mul_nonneg (G.p_nn x y) (h _)

theorem row (x : α) (hd : 0 < G.d x) : ∑ y, G.p x y = 1 := by
  simp only [p, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hd.ne'

theorem row_le (x : α) : ∑ y, G.p x y ≤ 1 := by
  rcases (G.d_nn x).eq_or_lt with hz | hp
  · simp [p, ← hz]
  · exact (G.row x hp).le

theorem source_pos {x y : α} (hp : 0 < G.p x y) : 0 < G.d x := by
  exact (G.d_nn x).lt_of_ne (fun h => by simp [p, ← h] at hp)

theorem flip (x y : α) : G.ratio y x = 1 / G.ratio x y := by
  rw [ratio, ratio, one_div, inv_div]

/-- Exact change of measure on every edge whose ratio lies in J. -/
theorem reversal (e : ℕ) (x y : α) (ht : InJ (G.ratio x y)) :
    G.nu e y * G.p y x = G.ratio x y ^ e * (G.nu e x * G.p x y) := by
  have hr : 0 < G.d y / G.d x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 13/4) ht.1
  have hx : G.d x ≠ 0 := by intro h; simp [h] at hr
  have hy : G.d y ≠ 0 := by intro h; simp [h] at hr
  unfold nu p ratio
  rw [G.symm y x, div_pow, pow_succ, pow_succ]
  field_simp

def S (x : α) (a : ℝ) := (G.avg x phi)^2 + G.avg x (loss a)
def m₁ (x : α) := G.avg x (fun t => t)
def m₂ (x : α) := G.avg x (fun t => t^2)
def U (x : α) (a : ℝ) :=
  (G.m₁ x - 2)^2 + (a - 1)^2 * (a - (G.m₂ x - G.m₁ x))^2

theorem variance (x : α) (hx : 0 < G.d x) : G.m₁ x ^ 2 ≤ G.m₂ x := by
  have h := G.avg_nn x (f := fun t => (t - G.m₁ x)^2) (fun t => sq_nonneg _)
  have eq : G.avg x (fun t => (t - G.m₁ x)^2) =
      G.m₂ x - 2 * G.m₁ x * G.m₁ x + (∑ y, G.p x y) * G.m₁ x ^ 2 := by
    change _ = G.avg x (fun t => t^2) - 2 * G.m₁ x * G.avg x (fun t => t) + _
    simp only [avg, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [eq, G.row x hx] at h
  linarith

theorem U_lower (x : α) (hx : 0 < G.d x) {a : ℝ} (ha : InI a) :
    1 / 16 ≤ G.U x a := by
  unfold U
  by_cases hm : G.m₁ x ≤ 7 / 4
  · have h : 1 / 16 ≤ (G.m₁ x - 2)^2 := by nlinarith
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : 21 / 16 ≤ G.m₂ x - G.m₁ x := by nlinarith [G.variance x hx]
  have h₂ : 1 / 4 ≤ (a - 1)^2 := by nlinarith [ha.2]
  have h₃ : 1 / 4 ≤ (a - (G.m₂ x - G.m₁ x))^2 := by
    have ht : a - (G.m₂ x - G.m₁ x) ≤ -1 / 2 := by linarith [ha.2]
    nlinarith [sq_nonneg (a - (G.m₂ x - G.m₁ x) + 1 / 2)]
  have hm' := mul_le_mul h₂ h₃ (by norm_num) (sq_nonneg _)
  linarith [sq_nonneg (G.m₁ x - 2)]

theorem loss_nn (a t : ℝ) : 0 ≤ loss a t := by unfold loss; positivity

theorem S_nn (x : α) (a : ℝ) : 0 ≤ G.S x a :=
  add_nonneg (sq_nonneg _) (G.avg_nn x (loss_nn a))

theorem U_nn (x : α) (a : ℝ) : 0 ≤ G.U x a := by unfold U; positivity

/-- On J a failed q test costs at least η² in the second term of S. -/
private theorem loss_lower {a t η : ℝ} (ha : InI a) (ht : InJ t)
    (hη : 0 < η) (hq : η < |q a t|) : η^2 ≤ loss a t := by
  obtain ⟨hl, hu⟩ := ha
  have ht' := ht.1
  have hd : 1 ≤ (t - a)^2 := by nlinarith
  have hr : q t a ≤ -1 := by unfold q; nlinarith
  have hr' : 1 ≤ q t a ^ 2 := by nlinarith
  have hb := pow_le_pow_left₀ hη.le hq.le 2
  rw [sq_abs] at hb
  calc
    _ = 1 * η^2 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hd hb (sq_nonneg _) (sq_nonneg _))
      hr' (by norm_num) (by positivity)

/-- A single pointwise bound handles both ways an outgoing ratio can fail. -/
private theorem phi_bound {η a : ℝ} (hη : 0 < η) (ha : InI a) (t : ℝ) :
    η^2 * phi t + η^2 / 2 ≤ 2 * η^2 * mark (Allowed η a t) + 2 * loss a t := by
  have hφ : phi t ≤ 1 := by unfold phi; nlinarith [sq_nonneg (t - 9 / 2)]
  have hb := mul_le_mul_of_nonneg_left hφ (sq_nonneg η)
  by_cases h : Allowed η a t
  · rw [mark_yes h]
    linarith [sq_nonneg η, loss_nn a t]
  rw [mark_no h]
  by_cases hj : InJ t
  · have hq : η < |q a t| := lt_of_not_ge (fun hq => h ⟨hj, hq⟩)
    linarith [loss_lower ha hj hη hq, sq_nonneg η]
  have ho : phi t ≤ -1 / 2 := by
    unfold phi
    unfold InJ at hj
    by_cases hl : 13 / 4 ≤ t
    · have hh : 23 / 4 < t := lt_of_not_ge (fun hh => hj ⟨hl, hh⟩)
      nlinarith
    · nlinarith
  linarith [mul_le_mul_of_nonneg_left ho (sq_nonneg η), loss_nn a t]

/-- Every good state permits at least one eighth of the neighbour law. -/
theorem allowed_mass (x : α) (hx : 0 < G.d x) {a η : ℝ} (ha : InI a)
    (hη : 0 < η) (hη' : η ≤ 1 / 100) (hs : G.S x a ≤ η^2 / 100) :
    1 / 8 ≤ G.avg x (fun t => mark (Allowed η a t)) := by
  unfold S at hs
  have hl := G.avg_nn x (loss_nn a)
  have hφ : -(1 / 10) ≤ G.avg x phi := by
    by_contra! h
    nlinarith
  have bound : η^2 * G.avg x phi + (η^2 / 2) * (∑ y, G.p x y) ≤
      2 * η^2 * G.avg x (fun t => mark (Allowed η a t)) + 2 * G.avg x (loss a) := by
    simp only [avg, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    linarith only [mul_le_mul_of_nonneg_left (phi_bound hη ha (G.ratio x y)) (G.p_nn x y)]
  rw [G.row x hx] at bound
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hη)
  linarith only [bound, hs, mul_le_mul_of_nonneg_left hφ (sq_nonneg η),
    sq_nonneg (G.avg x phi), sq_nonneg η]

#print axioms reversal
#print axioms U_lower
#print axioms allowed_mass

end Host
end TreeInequalities
