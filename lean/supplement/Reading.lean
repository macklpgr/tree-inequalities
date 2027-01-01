import Propagation

/-! Section 6. A vertex is exceptional if even one sufficiently heavy
interval misses every reciprocal. There is no disjointness hypothesis. -/

noncomputable section
open Finset
namespace TreeInequalities.Host
variable {α : Type*} [Fintype α] (G : Host α)

def Slot (δ η ρ : ℝ) (x : α) (u : ℝ) :=
  δ / 2 ≤ u ∧ u ≤ 1 / 20 ∧
    ρ ≤ G.avg x (fun t => mark (|t - (4 + u)| ≤ η))

def Missed (δ η ρ : ℝ) (x : α) :=
  ∃ u, G.Slot δ η ρ x u ∧ ¬ ∃ k : ℕ, |u - 1 / ((k : ℝ) + 1)| ≤ 25 * η / δ

variable {δ η ρ c : ℝ} {D : α → ℝ → ℝ}

/-- The reciprocals can be chosen for an entire tuple at once. -/
theorem simultaneous {ι : Type*} {x : α} (ok : ¬ G.Missed δ η ρ x)
    (u : ι → ℝ) (hu : ∀ i, G.Slot δ η ρ x (u i)) :
    ∃ k : ι → ℕ, ∀ i, |u i - 1 / ((k i : ℝ) + 1)| ≤ 25 * η / δ := by
  have h : ∀ i, ∃ n : ℕ, |u i - 1 / ((n : ℝ) + 1)| ≤ 25 * η / δ := by
    intro i
    by_contra hn
    exact ok ⟨u i, hu i, hn⟩
  exact Classical.skolem.mp h

private theorem missed_flow (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hη : 0 < η) (hs : η ≤ δ^2 / 1000) {x : α} (hm : G.Missed δ η ρ x) :
    ρ ≤ G.flow η x := by
  obtain ⟨u, ⟨hu, hu', hmass⟩, miss⟩ := hm
  refine hmass.trans (sum_le_sum ?_)
  intro y _
  apply mul_le_mul_of_nonneg_left _ (G.p_nn x y)
  dsimp only
  by_cases hv : |G.ratio x y - (4 + u)| ≤ η
  · have hb : G.Blocked η y (G.ratio y x) :=
      Classical.byContradiction fun hn => miss (G.read_edge hd hd' hη.le hs hu hu' hv hn)
    obtain ⟨hl, hr⟩ := abs_le.mp hv
    have hj : InJ (G.ratio x y) := by constructor <;> nlinarith
    rw [mark_yes hv, mark_yes (And.intro hj hb)]
  · rw [mark_no hv]
    exact mark_nonneg _

/-- Exceptional mass, retaining the improvement from reversing the first
edge. Use ρ = 1/(2N) in the paper. -/
theorem missed_mass (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) (sep : Separation D c)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2) (hη : 0 < η) (hs : η ≤ δ^2 / 1000) :
    c * η^4 * (3 : ℝ)^e * ρ * (∑ x, G.nu e x * mark (G.Missed δ η ρ x)) ≤
      3200 * G.error D e := by
  have hc := sep.pos
  have bound : ρ * (∑ x, G.nu e x * mark (G.Missed δ η ρ x)) ≤
      ∑ x, G.nu e x * G.flow η x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (G.nu_nn e x)
    by_cases hm : G.Missed δ η ρ x
    · rw [mark_yes hm, mul_one]
      exact G.missed_flow hd hd' hη hs hm
    · rw [mark_no hm, mul_zero]
      exact G.flow_nn _ _
  have hη' : η ≤ 1 / 100 := by nlinarith
  rw [mul_assoc (c * η^4 * 3^e), mul_assoc (c * η^4)]
  refine le_trans ?_ (G.propagation e he sep hη hη')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (3 : ℝ)^e)).trans
    (G.flow_total η e)

#print axioms simultaneous
#print axioms missed_mass

end TreeInequalities.Host
