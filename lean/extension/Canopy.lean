import Reading
import Mathlib.Data.Finset.Max

/-! Simultaneous propagation at arbitrarily many scales. Charge a state
only its largest blocked tolerance to the fourth power. -/
noncomputable section
open Finset
namespace TreeInequalities.Host
variable {α : Type*} [Fintype α] (G : Host α)
variable {D : α → ℝ → ℝ} {c : ℝ}

theorem error_nn (e : ℕ) (sep : Separation D c) : 0 ≤ G.error D e :=
  sum_nonneg fun x _ => mul_nonneg (G.nu_nn e x) (G.avg_nn x (G.cost_nn sep x))

/-- A single potential dominates every scale, even after a step. -/
private theorem envelope (τ : α → ℝ) (ht : ∀ i, 0 < τ i ∧ τ i ≤ 1 / 100)
    (sep : Separation D c) :
    ∃ L : α → ℝ → ℝ, (∀ x a, 0 ≤ L x a) ∧
      (∀ i x a, G.Blocked (τ i) x a → c * τ i ^ 4 ≤ L x a) ∧
      ∀ x, 0 < G.d x → ∀ a, L x a ≤ 1600 * G.cost D x a +
        8 * ∑ y, G.p x y * (mark (InJ (G.ratio x y)) * L y (G.ratio y x)) := by
  classical
  have ne : (univ : Finset α).Nonempty := by
    by_contra h
    have z := G.mass_sum
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at z
    norm_num at z
  let f (x : α) (a : ℝ) (i : α) := c * τ i ^ 4 * mark (G.Blocked (τ i) x a)
  choose m hm hmax using fun x a => exists_max_image univ (f x a) ne
  let L (x : α) (a : ℝ) := f x a (m x a)
  have hc := sep.pos
  have nn (x a) : 0 ≤ L x a :=
    mul_nonneg (by positivity) (mark_nonneg _)
  have dom (i x a) (hb : G.Blocked (τ i) x a) : c * τ i ^ 4 ≤ L x a := by
    have h := hmax x a i (mem_univ _)
    unfold f at h
    rw [mark_yes hb, mul_one] at h
    exact h
  refine ⟨L, nn, dom, ?_⟩
  intro x hx a
  let i := m x a
  let R := ∑ y, G.p x y * (mark (InJ (G.ratio x y)) * L y (G.ratio y x))
  have hr : 0 ≤ R := sum_nonneg fun y _ => mul_nonneg (G.p_nn x y)
    (mul_nonneg (mark_nonneg _) (nn _ _))
  have hcost := G.cost_nn sep x a
  change c * τ i ^ 4 * mark (G.Blocked (τ i) x a) ≤ 1600 * G.cost D x a + 8 * R
  by_cases hb : G.Blocked (τ i) x a
  · rw [mark_yes hb, mul_one]
    rcases le_or_gt (G.S x a) (τ i ^ 2 / 100) with hs | hs
    · have h : c * τ i ^ 4 * G.flow (τ i) x ≤ R := by
        unfold flow
        rw [mul_sum]
        apply sum_le_sum
        intro y _
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (G.p_nn x y)
        by_cases hj : InJ (G.ratio x y) ∧ G.Blocked (τ i) y (G.ratio y x)
        · rw [mark_yes hj, mark_yes hj.1, mul_one, one_mul]
          exact dom _ _ _ hj.2
        rw [mark_no hj, mul_zero]
        exact mul_nonneg (mark_nonneg _) (nn _ _)
      have hflow := G.flow_good hx (ht i).1 (ht i).2 hb hs
      linarith only [hcost, h, mul_le_mul_of_nonneg_left hflow (by positivity : 0 ≤ c * τ i ^ 4)]
    · have hn : τ i < |5 * a - 1| :=
        lt_of_not_ge (fun h => hb.2 ⟨0, .terminal h⟩)
      have hsq := pow_le_pow_left₀ (ht i).1.le hn.le 2
      rw [sq_abs] at hsq
      have h : c * (τ i ^ 2 / 100) * τ i ^ 2 * (1 / 16) ≤ G.cost D x a :=
        mul_le_mul (mul_le_mul (mul_le_mul (sep.lower x a hb.1) hs.le
          (by positivity) (sep.nonneg x a)) hsq (sq_nonneg _)
          (mul_nonneg (sep.nonneg x a) (G.S_nn x a))) (G.U_lower x hx hb.1)
          (by norm_num) (mul_nonneg (mul_nonneg (sep.nonneg x a)
            (G.S_nn x a)) (sq_nonneg _))
      linarith only [h, hr]
  rw [mark_no hb, mul_zero]
  positivity

/-- Each vertex can choose its own cutoff and tolerance. No summation
over bands or loss depending on their number is necessary. -/
theorem variable_mass (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) (sep : Separation D c)
    (δ τ : α → ℝ) (ρ : ℝ)
    (hd : ∀ x, 0 < δ x ∧ δ x ≤ 1/2)
    (ht : ∀ x, 0 < τ x ∧ τ x ≤ δ x ^ 2 / 1000) :
    (3 : ℝ)^e * (∑ x, G.nu e x * (c * τ x ^ 4 * ρ * mark (G.Missed (δ x) (τ x) ρ x))) ≤
      3200 * G.error D e := by
  obtain ⟨L, nn, dom, bound⟩ := G.envelope τ (fun i =>
    ⟨(ht i).1, by nlinarith [(hd i).1, (hd i).2, (ht i).2]⟩) sep
  let F (x y : α) := G.p x y * (mark (InJ (G.ratio x y)) * L y (G.ratio y x))
  let R x := ∑ y, F x y
  let A := ∑ x, G.nu e x * R x
  have fnn (x y) : 0 ≤ F x y :=
    mul_nonneg (G.p_nn x y) (mul_nonneg (mark_nonneg _) (nn _ _))
  have rn (x) : 0 ≤ R x := sum_nonneg fun y _ => fnn x y
  have an : 0 ≤ A := sum_nonneg fun x _ => mul_nonneg (G.nu_nn e x) (rn x)
  have rev : 3^e * A ≤ ∑ x, G.nu e x * G.avg x (L x) := by
    simp only [A, R, F, avg, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases h : InJ (G.ratio x y)
    · rw [mark_yes h, one_mul, ← mul_assoc (G.nu e x), ← mul_assoc (G.nu e y),
        G.reversal e x y h, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith [h.1]) e)
        (mul_nonneg (G.nu_nn e x) (G.p_nn _ _))) (nn _ _)
    rw [mark_no h, zero_mul, mul_zero, mul_zero, mul_zero]
    exact mul_nonneg (G.nu_nn e y) (mul_nonneg (G.p_nn y x) (nn _ _))
  have charge (x) : G.avg x (L x) ≤ 1600 * G.avg x (G.cost D x) + 8 * R x := by
    calc
      _ ≤ 1600 * G.avg x (G.cost D x) + 8 * R x * (∑ y, G.p x y) := by
        simp only [avg, mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro y _
        rcases (G.p_nn x y).eq_or_lt with hz | hp
        · simp [← hz]
        have h : L x (G.ratio x y) ≤ 1600 * G.cost D x (G.ratio x y) + 8 * R x :=
          bound x (G.source_pos hp) _
        linarith only [mul_le_mul_of_nonneg_left h hp.le]
      _ ≤ _ := by
        apply add_le_add le_rfl
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (rn x)) (G.row_le x)
  have tot : 3^e * A ≤ 1600 * G.error D e + 8 * A := by
    refine rev.trans ?_
    unfold A error
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    linarith only [mul_le_mul_of_nonneg_left (charge x) (G.nu_nn e x)]
  have hc := sep.pos
  refine le_trans (b := 3^e * A) ?_ (by linarith only [tot, mul_le_mul_of_nonneg_right he an])
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (G.nu_nn e x)
  by_cases hm : G.Missed (δ x) (τ x) ρ x
  · rw [mark_yes hm, mul_one]
    obtain ⟨u, ⟨hu, hu', mass⟩, miss⟩ := hm
    refine (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ c * τ x ^ 4)).trans ?_
    unfold avg
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    dsimp only
    by_cases hv : |G.ratio x y - (4 + u)| ≤ τ x
    · have hb : G.Blocked (τ x) y (G.ratio y x) :=
        Classical.byContradiction fun hn => miss (G.read_edge (hd x).1 (hd x).2
          (ht x).1.le (ht x).2 hu hu' hv hn)
      have hj : InJ (G.ratio x y) := by
        obtain ⟨hl, hr⟩ := abs_le.mp hv
        constructor <;> nlinarith [(hd x).1, (hd x).2, (ht x).2]
      unfold F
      rw [mark_yes hv, mul_one, mark_yes hj, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (dom _ _ _ hb) (G.p_nn x y)
    rw [mark_no hv, mul_zero, mul_zero]
    exact fnn _ _
  rw [mark_no hm, mul_zero]
  exact rn x

#print axioms variable_mass
end TreeInequalities.Host
