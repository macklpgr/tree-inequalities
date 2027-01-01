import Isolation

/-! A power-law threshold for *all* interval masses. No upper bound
on sampled ratios and no separation between the model slots are needed. -/
noncomputable section
open Finset
namespace TreeInequalities.Host
variable {α σ : Type} [Fintype α] [Fintype σ] (G : Host α) (x : α) (v : σ → ℝ)

def threshold (n : ℕ) (ε : ℝ) :=
  (ε * (shrink n ^ 2)^n)^(2*n) / (4 * 37^n)

theorem slot_mass {ε : ℝ} (hε : 0 < ε) (hu : ε ≤ 1) (hv : ∀ i, |v i| ≤ 5)
    (h : G.MomentsNear x v (threshold (Fintype.card σ) ε)) (i : σ) :
    1 / (2 * (Fintype.card σ : ℝ)) ≤ G.avg x (fun t => mark (|t-v i| ≤ ε)) := by
  let n := Fintype.card σ
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  obtain ⟨s, r, hs, hr, hr', low, pos, major⟩ := isolate v i hε hu
  let f := barrier v s (v i) r
  let A := f (v i)
  let m := G.avg x (fun t => mark (|t-v i| ≤ ε))
  have hsh := (shrink_ok n).1
  have hp : 0 < A := lt_of_lt_of_le (by
    change 0 < (ε*(shrink n^2)^n)^(2*n)
    positivity) low
  have upper : G.avg x f ≤ 3/2 * A * m := by
    unfold m avg
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    rw [mul_left_comm (3/2*A)]
    exact mul_le_mul_of_nonneg_left (major _) (G.p_nn x y)
  have hc : 0 ≤ threshold n ε := by unfold threshold; positivity
  have bound : |G.gap x v f| ≤ A / 4 := by
    refine (G.barrier_bound x v hc hv h s hs (hv i) hr.le hr').trans ?_
    change 37^n * threshold n ε ≤ A / 4
    unfold threshold
    calc
      _ = (ε*(shrink n^2)^n)^(2*n) / 4 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right low (by norm_num)
  have lo : A ≤ ∑ j, f (v j) := single_le_sum (f := fun j => f (v j))
    (fun j _ => pos j) (mem_univ i)
  have hgap : -(A/4) ≤ (n:ℝ)*G.avg x f - ∑ j, f (v j) := (abs_le.mp bound).1
  change 1 / (2 * (n : ℝ)) ≤ m
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [lo, hgap, mul_le_mul_of_nonneg_left upper hn.le]

#print axioms slot_mass
end TreeInequalities.Host
