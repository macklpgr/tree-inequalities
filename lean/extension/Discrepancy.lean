import Margin

/-! Explicit estimates for the mass part of decoder stability.
Compare the graph law to a uniform list of real slots. -/
noncomputable section
open Finset
namespace TreeInequalities.Host
variable {α σ : Type} [Fintype α] [Fintype σ] (G : Host α) (x : α) (v : σ → ℝ)

/-- Unnormalized difference, avoiding denominators. -/
def gap (f : ℝ → ℝ) := (Fintype.card σ : ℝ) * G.avg x f - ∑ i, f (v i)

private theorem gap_quad (f : ℝ → ℝ) (a : ℝ) :
    G.gap x v (fun t => (t-a)^2 * f t) =
      G.gap x v (fun t => t^2 * f t) - 2*a*G.gap x v (fun t => t * f t) +
        a^2 * G.gap x v f := by
  have eq : (fun t => (t-a)^2 * f t) =
      (fun t => t^2 * f t - 2*a*(t*f t) + a^2*f t) := by funext t; ring
  rw [eq]
  have h : G.avg x (fun t => t^2 * f t - 2*a*(t*f t) + a^2*f t) =
      G.avg x (fun t => t^2 * f t) - 2*a*G.avg x (fun t => t*f t) + a^2*G.avg x f := by
    simp only [avg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  unfold gap
  rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

private theorem quad_bound {a C : ℝ} (ha : |a| ≤ 5) (f : ℝ → ℝ)
    (h₀ : |G.gap x v f| ≤ C)
    (h₁ : |G.gap x v (fun t => t * f t)| ≤ C)
    (h₂ : |G.gap x v (fun t => t^2 * f t)| ≤ C) :
    |G.gap x v (fun t => (t-a)^2 * f t)| ≤ 36*C := by
  rw [gap_quad]
  have h : 0 ≤ C := (abs_nonneg _).trans h₀
  have hp : |2*a*G.gap x v (fun t => t*f t)| ≤ 10*C := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by norm_num)
  have hq : |a^2 * G.gap x v f| ≤ 25*C := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (by nlinarith [abs_nonneg a]) h₀ (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by
    have h' := abs_sub (G.gap x v (fun t => t^2 * f t))
      (2*a*G.gap x v (fun t => t*f t))
    linarith only [h', hp, hq, h₂])

def factors (s : Finset σ) (t : ℝ) := ∏ i ∈ s, (t - v i)^2

omit [Fintype σ] in
theorem factors_nn (s : Finset σ) (t : ℝ) : 0 ≤ factors v s t :=
  prod_nonneg fun _ _ => sq_nonneg _

def MomentsNear (C : ℝ) := ∀ k : ℕ, k ≤ 2 * Fintype.card σ →
  |G.gap x v (fun t => t^k)| ≤ C

private theorem factor_bound {C : ℝ} (hv : ∀ i, |v i| ≤ 5)
    (near : G.MomentsNear x v C) (s : Finset σ) (k : ℕ)
    (h : 2*s.card+k ≤ 2*Fintype.card σ) :
    |G.gap x v (fun t => t^k * factors v s t)| ≤ 36^s.card*C := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [factors] using near k (by simpa using h)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h ⊢
    have eq : (fun t => t^k * factors v (insert i s) t) =
        (fun t => (t-v i)^2 * (t^k * factors v s t)) := by
      funext t
      unfold factors
      rw [prod_insert hi, mul_left_comm]
    rw [eq, pow_succ', mul_assoc]
    apply G.quad_bound x v (hv i) _ (ih k (by omega))
    · simpa only [pow_succ', mul_assoc] using ih (k+1) (by omega)
    · simpa only [pow_add, mul_assoc] using ih (2+k) (by omega)

def barrier (s : Finset σ) (w r t : ℝ) := (r^2 - (t-w)^2) * factors v s t

theorem barrier_bound {C : ℝ} (hc : 0 ≤ C) (hv : ∀ i, |v i| ≤ 5)
    (near : G.MomentsNear x v C) (s : Finset σ) (hs : s.card < Fintype.card σ)
    {w r : ℝ} (hw : |w| ≤ 5) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |G.gap x v (barrier v s w r)| ≤ 37^(Fintype.card σ)*C := by
  have h₀ : |G.gap x v (factors v s)| ≤ 36^s.card*C := by
    simpa only [pow_zero, one_mul] using G.factor_bound x v hv near s 0 (by omega)
  have h₁ := G.quad_bound x v hw (factors v s) h₀
    (by simpa only [pow_one] using G.factor_bound x v hv near s 1 (by omega))
    (G.factor_bound x v hv near s 2 (by omega))
  have heq : G.gap x v (barrier v s w r) =
      r^2 * G.gap x v (factors v s) - G.gap x v (fun t => (t-w)^2 * factors v s t) := by
    have he : G.avg x (barrier v s w r) =
        r^2 * G.avg x (factors v s) - G.avg x (fun t => (t-w)^2 * factors v s t) := by
      simp only [avg, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by unfold barrier; ring
    unfold gap
    rw [he]
    simp only [barrier, sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_pow, abs_of_nonneg hr]
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (G.gap x v (factors v s)))
    (show r^2 ≤ 1 by nlinarith)).trans h₀
  calc
    _ ≤ 37 * (36^s.card*C) := by linarith only [h₁, h₂]
    _ ≤ 37 * (37^s.card*C) := by gcongr; norm_num
    _ = 37^(s.card+1)*C := by rw [pow_succ', mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hs) hc

#print axioms barrier_bound
end TreeInequalities.Host
