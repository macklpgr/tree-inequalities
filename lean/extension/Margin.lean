import Canopy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace TreeInequalities

/-- Constants for Section 7. The exponent A is allowed to be as small
as sb+2. J multiplies the defect and K the global cost. -/
structure Budget (s : ℕ) where
  b : ℕ
  k : ℕ
  A : ℕ
  l : ℕ
  c₀ : ℝ
  c₁ : ℝ
  M : ℝ
  L : ℝ
  ρ : ℝ
  t : ℝ
  J : ℝ
  K : ℝ
  scale : s*b + 2 ≤ A
  even : Even l
  path : A * 4 ≤ l
  defect : A * k ≤ l
  sep : 0 < c₀
  stable : 0 < c₁
  bound : 1 ≤ M
  lip : 0 ≤ L
  mass : 0 < ρ
  pos : 0 < t
  small : t ≤ 1/1000
  slack : 26 * L * t < (1/4)^ (s*b)
  large : 1 < J * c₁
  medium : M < J * c₁ * t^k
  pay : 3200 * (M^2 / (c₀ * t^4 * ρ)) < K

namespace Budget
variable {s : ℕ} (P : Budget s)
def tol (d : ℝ) := P.t * d ^ P.A
def cut (z : ℝ) : ℝ := if 0 < |z| ∧ |z| ≤ 1/2 then |z| else 1/2

theorem cut_ok (z : ℝ) : 0 < cut z ∧ cut z ≤ 1/2 := by
  unfold cut
  split
  · assumption
  norm_num

theorem tol_ok {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) :
    0 < P.tol d ∧ P.tol d ≤ d^2/1000 := by
  have hp := P.pos
  have ha := P.scale
  unfold tol
  refine ⟨by positivity, ?_⟩
  have h := pow_le_pow_of_le_one hd.le (by linarith : d ≤ 1) (show 2 ≤ P.A by omega)
  exact (mul_le_mul P.small h (by positivity) (by norm_num)).trans_eq (by ring)

theorem lpos : 0 < P.l := by have := P.scale; have := P.path; omega

theorem Jpos : 0 < P.J := pos_of_mul_pos_left (by linarith [P.large] : 0 < P.J * P.c₁)
  P.stable.le

private theorem tol_error {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) :
    P.L * (P.tol d + 25 * P.tol d / d) < (d/4)^(s*P.b) := by
  have hl := P.lip
  have hp := P.pos
  have ha := P.scale
  have h := pow_le_pow_of_le_one hd.le (by linarith : d ≤ 1)
    (show s*P.b + 1 ≤ P.A by omega)
  rw [pow_succ] at h
  have h' : P.tol d ≤ P.t * d^(s*P.b) * d := by
    unfold tol
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hp.le
  have h₁ := h'.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₂ : 25 * P.tol d / d ≤ 25 * (P.t * d^(s*P.b)) :=
    (div_le_iff₀ hd).mpr (by linarith only [h'])
  calc
    _ ≤ P.L * (P.t * d^(s*P.b) + 25 * (P.t * d^(s*P.b))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hl
    _ = 26 * P.L * P.t * d^(s*P.b) := by ring
    _ < (1/4)^ (s*P.b) * d^(s*P.b) :=
      mul_lt_mul_of_pos_right P.slack (by positivity)
    _ = _ := by rw [← mul_pow]; ring

end Budget

def recip {ι : Type*} (n : ι → ℕ) (i : ι) : ℝ := 1 / ((n i : ℝ) + 1)

namespace Host
variable {α ι : Type*} [Fintype α] [Fintype ι] (G : Host α)
variable (P : Budget (Fintype.card ι))

/-- Data returned at accuracy ε. This uses the last elementary coordinate
and the heavy intervals, with multiplicities allowed. -/
def Decoded (ρ : ℝ) (x : α) (z ε : ℝ) (u : ι → ℝ) :=
  |z - ∏ i, u i| ≤ ε ∧ ∀ i, 0 ≤ u i ∧ u i ≤ 1/20 ∧
    ρ ≤ G.avg x (fun t => mark (|t - (4 + u i)| ≤ ε))

/-- Transfer the arithmetic margin to the observed score at a vertex.
The comparison is only required on the unit cube. -/
theorem transfer {x : α} {z B : ℝ} (hd : 0 < |z|) (hu : |z| ≤ 1/2)
    (u : ι → ℝ) (h : G.Decoded P.ρ x z (P.tol |z|) u)
    (g : (ι → ℝ) → ℝ)
    (margin : ∀ n, (∏ i, recip n i)^P.b ≤ g (recip n))
    (compare : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ∀ r : ℝ,
      (∀ i, |u i - w i| ≤ r) → |B - g w| ≤ P.L * (P.tol |z| + r))
    (ok : ¬ G.Missed |z| (P.tol |z|) P.ρ x) : 0 < B := by
  classical
  obtain ⟨hp, hs⟩ := P.tol_ok hd hu
  have slots (i : ι) : G.Slot |z| (P.tol |z|) P.ρ x (u i) := by
    refine ⟨?_, (h.2 i).2⟩
    have hprod : ∏ j, u j ≤ u i := by
      rw [← prod_erase_mul _ _ (mem_univ i)]
      exact mul_le_of_le_one_left (h.2 i).1 (prod_le_one₀
        (fun j _ => (h.2 j).1) (fun j _ => by linarith [(h.2 j).2.1]))
    have hn := prod_nonneg (s := univ) (f := u) (fun j _ => (h.2 j).1)
    have ha := abs_le.mp h.1
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hu hs ⊢
      rw [abs_of_nonneg hz] at ha
      nlinarith [ha.2]
    rw [abs_of_nonpos hz] at hu hs ha ⊢
    nlinarith [ha.1]
  obtain ⟨n, hn⟩ := G.simultaneous ok u slots
  have hw (i) : 0 ≤ recip n i ∧ recip n i ≤ 1 := by
    unfold recip
    constructor
    · positivity
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have lower (i) : |z| / 4 ≤ recip n i := by
    have hr : 25 * P.tol |z| / |z| ≤ |z| / 4 :=
      (div_le_iff₀ hd).mpr (by nlinarith)
    have hi : |u i - recip n i| ≤ 25 * P.tol |z| / |z| := hn i
    linarith [(abs_le.mp hi).2, (slots i).1]
  have hp' := prod_le_prod₀ (s := univ) (f := fun _ : ι => |z|/4)
    (g := recip n) (fun _ _ => by positivity) (fun i _ => lower i)
  rw [prod_const, card_univ] at hp'
  have hpow := pow_le_pow_left₀ (by positivity) hp' P.b
  rw [← pow_mul] at hpow
  have herr := lt_of_le_of_lt (compare (recip n) hw _ hn) (P.tol_error hd hu)
  linarith only [(abs_lt.mp herr).1, hpow, margin n]

#print axioms transfer
end Host
end TreeInequalities
