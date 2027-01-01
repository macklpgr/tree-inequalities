import Statistic
import SlotMass

/-! The sum of squared power-sum residuals from Section 5. -/
noncomputable section
open Finset
namespace TreeInequalities.Site

def residual (n : ℕ) (R : Site → ℕ → ℝ) (p : Site) :=
  ∑ i : Fin (2*n), (p.m (i.val+1) - R p (i.val+1))^2

theorem residual_nn (n : ℕ) (R : Site → ℕ → ℝ) (p : Site) :
    0 ≤ residual n R p := sum_nonneg fun _ _ => sq_nonneg _

theorem residual_form {n : ℕ} {R : Site → ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ 2*n → Form (4*j) (fun p => R p j)) :
    Form (16*n) (residual n R) := by
  apply Form.sum (f := fun i : Fin (2*n) => fun p => (p.m (i.val+1) - R p (i.val+1))^2)
  intro i
  have h₁ := (Form.moment (i.val+1)).raise (by omega : i.val+1+1 ≤ 8*n)
  have h₂ := (h (i.val+1) (by omega) (by omega)).raise (by omega : 4*(i.val+1) ≤ 8*n)
  exact ((h₁.sub h₂).pow 2).raise (by omega)

theorem residual_controls {n : ℕ} {R : Site → ℕ → ℝ} {p : Site}
    {t : ℝ} (ht : 0 ≤ t) (h : residual n R p ≤ t^2)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2*n) : |p.m j - R p j| ≤ t := by
  have h₁ : (p.m j - R p j)^2 ≤ residual n R p := by
    let i : Fin (2*n) := ⟨j-1, by omega⟩
    have he : i.val+1 = j := by unfold i; simp; omega
    have hb := single_le_sum (s := univ)
      (f := fun k : Fin (2*n) => (p.m (k.val+1) - R p (k.val+1))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [he] at hb
    exact hb
  exact abs_le.mpr (by constructor <;> nlinarith)

/-- The approximation input on model moments R implies the required
unnormalized approximation on the observed graph moments. -/
theorem residual_transfer {n : ℕ} {R : Site → ℕ → ℝ} {p : Site}
    {t : ℝ} (ht : 0 ≤ t) (hn : 0 < n) (h : residual n R p ≤ (t/(2*n))^2)
    {v : Fin n → ℝ} {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2*n)
    (ha : |(n : ℝ)*R p j - ∑ i, v i^j| ≤ t/2) :
    |(n : ℝ)*p.m j - ∑ i, v i^j| ≤ t := by
  have hm := residual_controls (by positivity) h hj hj'
  have h₁ : |(n:ℝ)*p.m j - n*R p j| ≤ t/2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans_eq (by field_simp)
  exact (abs_sub_le _ ((n:ℝ)*R p j) _).trans (by linarith only [ha,h₁])

namespace Decoder
variable {r : Type} {F : Decoder r}

/-- It suffices to check the individual Newton power-sum weights
and the three remaining local polynomial bounds. -/
theorem weights_of_residual {n Z B : ℕ} {R : Site → ℕ → ℝ}
    (hΔ : F.Δ = residual n R)
    (h : ∀ j, 1 ≤ j → j ≤ 2*n → Form (4*j) (fun p => R p j))
    (hp : Test (4*n) (fun p a _ => F.root p a))
    (hz : Form Z F.z) (hb : ∀ j, Form B (fun p => F.H p j)) :
    F.Weights n Z B := ⟨hΔ.symm ▸ residual_form h, hp, hz, hb⟩

theorem paper_size {s l b : ℕ} (hs : 0 < s) (hl : 1 ≤ l) :
    let N := 4*s
    let E := 16*N+18+8*s*(l+b)
    16*N+22 ≤ E ∧ 16*N+18+2*(4*s*l+4*s*b) ≤ E ∧ 16 ≤ (3:ℝ)^(E-1) := by
  dsimp
  have h : 1 ≤ s*l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  exact le_trans (by norm_num : (16:ℝ) ≤ 3^3)
    (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms residual_form
#print axioms residual_transfer
#print axioms weights_of_residual
#print axioms paper_size
end Decoder
end TreeInequalities.Site

namespace TreeInequalities.Host
variable {α : Type} [Fintype α] (G : Host α)

/-- Direct interval test for the sum-of-squares defect. Only positive
orders are required from the power-sum formulas. -/
theorem residual_mass {n : ℕ} (hn : 0 < n) (x : α) (hx : 0 < G.d x)
    (R : Site → ℕ → ℝ) (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 5)
    {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1)
    (hd : Site.residual n R (Site.Decoder.atVertex G x) ≤ (threshold n ε/(2*n))^2)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ 2*n →
      |(n : ℝ)*R (Site.Decoder.atVertex G x) k - ∑ i, v i^k| ≤ threshold n ε/2)
    (i : Fin n) :
    1 / (2*(n:ℝ)) ≤ G.avg x (fun t => mark (|t-v i| ≤ ε)) := by
  have ht : 0 ≤ threshold n ε := by unfold threshold; positivity
  have h : G.MomentsNear x v (threshold (Fintype.card (Fin n)) ε) := by
    intro k hk
    unfold gap
    rw [Fintype.card_fin] at hk ⊢
    cases k with
    | zero =>
      simp only [pow_zero, avg, mul_one, G.row x hx, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, sub_self, abs_zero]
      exact ht
    | succ k =>
      exact Site.residual_transfer ht hn hd (Nat.succ_pos _) hk (hm _ (Nat.succ_pos _) hk)
  simpa only [Fintype.card_fin] using G.slot_mass x v hp hu hv h i

#print axioms residual_mass
end TreeInequalities.Host
