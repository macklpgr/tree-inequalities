import SlotMass
import Statistic

/-! Reduction to approximation by real slot tuples. The approximation
hypothesis concerns only polynomial quantities, never interval mass. -/
noncomputable section
open Finset
namespace TreeInequalities.Site.Decoder
open Host
variable {r ι σ : Type} [Fintype ι] [Fintype σ]

def radius (n : ℕ) (ε : ℝ) := min (ε/10) (min (threshold n ε) ((1/10)^n / 2))

theorem radius_ok (n : ℕ) {ε : ℝ} (hp : 0 < ε) :
    0 < radius n ε ∧ radius n ε ≤ ε/10 ∧ radius n ε ≤ threshold n ε ∧
      radius n ε ≤ (1/10)^n / 2 := by
  have := (shrink_ok n).1
  unfold radius
  refine ⟨?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  unfold threshold
  positivity

/-- One polynomial approximation, at a specified accuracy. The choices
of v and u need not depend continuously on the law. -/
structure Model (F : Decoder r) (g : (ι → ℝ) → r → ℝ) (p : Site)
    (L τ : ℝ) (u : ι → ℝ) (v : σ → ℝ) : Prop where
  rangeU : ∀ i, 0 ≤ u i ∧ u i ≤ 1/20
  rangeV : ∀ j, (0 ≤ v j ∧ v j ≤ 1/20) ∨ (4 ≤ v j ∧ v j ≤ 5)
  large : ∀ i, ∃ j, v j = 4 + u i
  last : |F.z p - ∏ i, u i| ≤ τ
  value : ∀ j, |F.H p j - g u j| ≤ L * τ
  polynomial : ∀ a, InI a → |F.root p a - ∏ j, (a - v j)| ≤ τ
  moments : ∀ k : ℕ, k ≤ 2 * Fintype.card σ →
    |(Fintype.card σ : ℝ) * p.m k - ∑ j, v j ^ k| ≤ τ

variable {F : Decoder r} {g : (ι → ℝ) → r → ℝ} {p : Site}
  {L τ : ℝ} {u : ι → ℝ} {v : σ → ℝ}

theorem Model.bounded (a : Model F g p L τ u v) (j : σ) : |v j| ≤ 5 := by
  rcases a.rangeV j with h | h <;> apply abs_le.mpr <;> constructor <;> linarith [h.1, h.2]

theorem Model.root_lower (h : Model F g p L τ u v)
    (ht : τ ≤ (1/10)^(Fintype.card σ)/2) {a : ℝ} (ha : InI a) :
    ((1/10)^(Fintype.card σ)/2)^2 ≤ F.root p a ^ 2 := by
  have hl (j : σ) : 1/10 ≤ |a - v j| := by
    rcases h.rangeV j with hj | hj
    · linarith [ha.1, hj.2, le_abs_self (a-v j)]
    linarith [ha.2, hj.1, neg_le_abs (a-v j)]
  have hb := prod_le_prod₀ (s := univ) (f := fun _ : σ => (1:ℝ)/10)
    (g := fun j => |a - v j|) (fun _ _ => by norm_num) (fun j _ => hl j)
  rw [prod_const, card_univ, ← abs_prod] at hb
  have h' : (1/10)^(Fintype.card σ)/2 ≤ |F.root p a| := by
    have hi := abs_sub_abs_le_abs_sub (∏ j, (a-v j)) (F.root p a)
    rw [abs_sub_comm (∏ j, (a-v j))] at hi
    linarith [h.polynomial a ha]
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h' 2

theorem Model.moment_bound (h : Model F g p L τ u v) (ht : τ ≤ 1)
    (hn : 2 ≤ Fintype.card σ) (k : ℕ) (hk : k ≤ 4) : |p.m k| ≤ 626 := by
  have ha : |∑ j, (v j)^k| ≤ (Fintype.card σ : ℝ)*625 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : σ, (625:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (h.bounded i) k).trans
          ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hk).trans (by norm_num))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hp : (2:ℝ) ≤ Fintype.card σ := by exact_mod_cast hn
  have hm := (h.moments k (by omega)).trans ht
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < Fintype.card σ)
  have hh : |(Fintype.card σ : ℝ) * p.m k| ≤ (Fintype.card σ : ℝ)*626 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2,
      (abs_le.mp ha).1, (abs_le.mp ha).2]
  rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh

def gramCap : ℝ := (2*626^2 + 626*(2*626^2) + 626*(2*626^2))^2

theorem gram_bound (hm : ∀ i, i ≤ 4 → |p.m i| ≤ 626) : gram p ≤ gramCap := by
  have prod (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) : |p.m i * p.m j| ≤ 626^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hm i hi) (hm j hj) (abs_nonneg _) (by norm_num)
  have diff (i j k l : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (hk : k ≤ 4) (hl : l ≤ 4) :
      |p.m i * p.m j - p.m k * p.m l| ≤ 2 * 626^2 :=
    (abs_sub _ _).trans (by linarith only [prod i j hi hj, prod k l hk hl])
  unfold gram gramCap
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (diff _ _ _ _ (by decide) (by decide) (by decide) (by decide)) ?_)) ?_)
  all_goals
    rw [abs_mul]
    exact mul_le_mul (hm _ (by decide)) (diff _ _ _ _ (by decide) (by decide) (by decide)
      (by decide)) (abs_nonneg _) (by norm_num)

end TreeInequalities.Site.Decoder
