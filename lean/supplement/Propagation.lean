import Hosts

/-! Section 5. The exceptional set is defined by nonexistence of a
finite path, without any bound on the number of moves. -/

noncomputable section
open Finset
namespace TreeInequalities.Host
variable {α : Type*} [Fintype α] (G : Host α)

inductive Reaches (η : ℝ) : α → ℝ → ℕ → Prop where
  | terminal {x a} (test : |5 * a - 1| ≤ η) : Reaches η x a 0
  | move {x y a k} (nonterminal : η < |5 * a - 1|) (good : G.S x a ≤ η^2 / 100)
      (edge : 0 < G.p x y) (ok : Allowed η a (G.ratio x y))
      (tail : Reaches η y (G.ratio y x) k) : Reaches η x a (k + 1)

/-- States outside the support can be included as they have mass zero. -/
def Blocked (η : ℝ) (x : α) (a : ℝ) := InI a ∧ ¬ ∃ k, G.Reaches η x a k

theorem countdown_of_reaches {η a : ℝ} {x : α} {k : ℕ} (h : G.Reaches η x a k) :
    Countdown η (1 / a - 4) k := by
  induction h with
  | terminal test =>
    apply Countdown.stop
    simpa [one_div] using test
  | @move x y a k _ _ _ ok _ ih =>
    rw [G.flip, one_div, one_div, inv_inv] at ih
    apply Countdown.step _ ih
    simpa [one_div] using ok

/-- The state after an initial edge reads the positive integer k+1. -/
theorem read_edge {δ η u : ℝ} {x y : α}
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2) (hη : 0 ≤ η) (hs : η ≤ δ^2 / 1000)
    (hu : δ / 2 ≤ u) (hu' : u ≤ 1 / 20) (hv : |G.ratio x y - (4 + u)| ≤ η)
    (hb : ¬ G.Blocked η y (G.ratio y x)) :
    ∃ k : ℕ, |u - 1 / ((k : ℝ) + 1)| ≤ 25 * η / δ := by
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  have hj : InJ (G.ratio x y) := by constructor <;> nlinarith
  have hi : InI (G.ratio y x) := by rw [G.flip]; exact reverse_mem hj
  obtain ⟨k, hk⟩ := not_not.mp (fun h => hb ⟨hi, h⟩)
  have hc := G.countdown_of_reaches hk
  rw [G.flip, one_div, one_div, inv_inv] at hc
  refine ⟨k, read_integer hc hd hd' hη hs hu hu' ?_⟩
  rw [show G.ratio x y - 4 - u = G.ratio x y - (4 + u) by ring]
  exact hv

/-- Probability of moving along a J edge whose reversal is blocked. -/
def flow (η : ℝ) (x : α) :=
  ∑ y, G.p x y * mark (InJ (G.ratio x y) ∧ G.Blocked η y (G.ratio y x))

theorem flow_nn (η : ℝ) (x : α) : 0 ≤ G.flow η x :=
  sum_nonneg fun y _ => mul_nonneg (G.p_nn x y) (mark_nonneg _)

theorem flow_good {η a : ℝ} {x : α} (hx : 0 < G.d x)
    (hη : 0 < η) (hη' : η ≤ 1 / 100) (hb : G.Blocked η x a)
    (hs : G.S x a ≤ η^2 / 100) : 1 / 8 ≤ G.flow η x := by
  have hn : η < |5 * a - 1| :=
    lt_of_not_ge (fun h => hb.2 ⟨0, .terminal h⟩)
  refine (G.allowed_mass x hx hb.1 hη hη' hs).trans (sum_le_sum ?_)
  intro y _
  rcases (G.p_nn x y).eq_or_lt with hz | hp
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hp.le
  dsimp only
  by_cases ok : Allowed η a (G.ratio x y)
  · have hi : InI (G.ratio y x) := by rw [G.flip]; exact reverse_mem ok.1
    have bt : G.Blocked η y (G.ratio y x) := by
      refine ⟨hi, ?_⟩
      rintro ⟨k, hk⟩
      exact hb.2 ⟨k + 1, .move hn hs hp ok hk⟩
    rw [mark_yes ok, mark_yes (And.intro ok.1 bt)]
  · rw [mark_no ok]
    exact mark_nonneg _

/-- The only decoder input needed for propagation. D stands for
D_*(a, μ_x). Its separation on I is part 1 of the stability lemma. -/
structure Separation (D : α → ℝ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  nonneg : ∀ x a, 0 ≤ D x a
  lower : ∀ x a, InI a → c ≤ D x a

def cost (D : α → ℝ → ℝ) (x : α) (a : ℝ) :=
  D x a * G.S x a * (5 * a - 1)^2 * G.U x a

def error (D : α → ℝ → ℝ) (e : ℕ) :=
  ∑ x, G.nu e x * G.avg x (G.cost D x)

def omega (η : ℝ) (e : ℕ) :=
  ∑ x, G.nu e x * G.avg x (fun a => mark (G.Blocked η x a))

variable {D : α → ℝ → ℝ} {c η : ℝ}

theorem cost_nn (sep : Separation D c) (x : α) (a : ℝ) : 0 ≤ G.cost D x a :=
  mul_nonneg (mul_nonneg (mul_nonneg (sep.nonneg x a) (G.S_nn x a))
    (sq_nonneg _)) (G.U_nn x a)

private theorem bad_cost (sep : Separation D c) {x : α} {a : ℝ}
    (hx : 0 < G.d x) (hη : 0 < η) (hb : G.Blocked η x a)
    (hs : η^2 / 100 < G.S x a) : c * η^4 ≤ 1600 * G.cost D x a := by
  have hn : η < |5 * a - 1| :=
    lt_of_not_ge (fun h => hb.2 ⟨0, .terminal h⟩)
  have ht := pow_le_pow_left₀ hη.le hn.le 2
  rw [sq_abs] at ht
  have h : c * (η^2 / 100) * η^2 * (1 / 16) ≤ G.cost D x a :=
    mul_le_mul (mul_le_mul (mul_le_mul (sep.lower x a hb.1) hs.le
      (by positivity) (sep.nonneg x a)) ht (sq_nonneg _)
        (mul_nonneg (sep.nonneg x a) (G.S_nn x a))) (G.U_lower x hx hb.1)
          (by norm_num) (mul_nonneg (mul_nonneg (sep.nonneg x a) (G.S_nn x a)) (sq_nonneg _))
  linarith only [h]

private theorem state_bound (sep : Separation D c) (hη : 0 < η) (hη' : η ≤ 1 / 100)
    {x : α} (hx : 0 < G.d x) (a : ℝ) :
    c * η^4 * mark (G.Blocked η x a) ≤
      1600 * G.cost D x a + 8 * (c * η^4) * G.flow η x := by
  have hc := sep.pos
  have hcost := G.cost_nn sep x a
  have hf := G.flow_nn η x
  by_cases hb : G.Blocked η x a
  · rw [mark_yes hb, mul_one]
    rcases le_or_gt (G.S x a) (η^2 / 100) with hs | hs
    · have h := mul_le_mul_of_nonneg_left (G.flow_good hx hη hη' hb hs)
        (by positivity : 0 ≤ c * η^4)
      linarith only [h, hcost]
    · exact (G.bad_cost sep hx hη hb hs).trans (le_add_of_nonneg_right (by positivity))
  · rw [mark_no hb, mul_zero]
    positivity

/-- Average over incoming edges before summing over vertices. The same
flow can serve many states but their probabilities sum to at most one. -/
private theorem vertex_bound (sep : Separation D c) (hη : 0 < η) (hη' : η ≤ 1 / 100)
    (x : α) : c * η^4 * G.avg x (fun a => mark (G.Blocked η x a)) ≤
      1600 * G.avg x (G.cost D x) + 8 * (c * η^4) * G.flow η x := by
  have hc := sep.pos
  have hf := G.flow_nn η x
  calc
    _ ≤ 1600 * G.avg x (G.cost D x) + 8 * (c * η^4) * G.flow η x * (∑ y, G.p x y) := by
      simp only [avg, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro y _
      rcases (G.p_nn x y).eq_or_lt with hz | hp
      · simp [← hz]
      have h := G.state_bound sep hη hη' (G.source_pos hp) (G.ratio x y)
      linarith only [mul_le_mul_of_nonneg_left h hp.le]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (G.row_le x)
        (by positivity : 0 ≤ 8 * (c * η^4) * G.flow η x)
      rw [mul_one] at h
      exact add_le_add le_rfl h

/-- Reverse every contributing edge and sum. Each ordered pair on the
right occurs just once, including when several neighbours share a ratio. -/
theorem flow_total (η : ℝ) (e : ℕ) :
    (3 : ℝ)^e * (∑ x, G.nu e x * G.flow η x) ≤ G.omega η e := by
  simp only [flow, omega, avg, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases h : InJ (G.ratio x y) ∧ G.Blocked η y (G.ratio y x)
  · rw [mark_yes h, mark_yes h.2, mul_one, mul_one, G.reversal e x y h.1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith [h.1.1]) e)
      (mul_nonneg (G.nu_nn e x) (G.p_nn x y))
  · rw [mark_no h, mul_zero, mul_zero, mul_zero]
    exact mul_nonneg (G.nu_nn e y) (mul_nonneg (G.p_nn y x) (mark_nonneg _))

/-- The propagation lemma in cleared form. With E = e+1 its size
condition is 16 ≤ 3^e. The constant 3200 is 2 times 1600. -/
theorem propagation (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) (sep : Separation D c)
    (hη : 0 < η) (hη' : η ≤ 1 / 100) :
    c * η^4 * G.omega η e ≤ 3200 * G.error D e := by
  have hc := sep.pos
  have hf : 0 ≤ ∑ x, G.nu e x * G.flow η x :=
    sum_nonneg fun x _ => mul_nonneg (G.nu_nn e x) (G.flow_nn η x)
  have absorb := (mul_le_mul_of_nonneg_right he hf).trans (G.flow_total η e)
  have h : c * η^4 * G.omega η e ≤
      1600 * G.error D e + 8 * (c * η^4) * (∑ x, G.nu e x * G.flow η x) := by
    unfold omega error
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    linarith only [mul_le_mul_of_nonneg_left (G.vertex_bound sep hη hη' x) (G.nu_nn e x)]
  linarith only [h, mul_le_mul_of_nonneg_left absorb (by positivity : 0 ≤ c * η^4)]

#print axioms read_edge
#print axioms flow_total
#print axioms propagation

end TreeInequalities.Host
