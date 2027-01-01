import Duality

/-! Choose the two penalties after fixing the arithmetic and decoder
constants. An approximation exponent a costs a factor of 2N for mass. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities
namespace Budget

theorem calibrate {s b k A l : ℕ} (ha : s*b+2 ≤ A) (hl : Even l)
    (h₁ : A*4 ≤ l) (h₂ : A*k ≤ l)
    {c₀ c₁ M L ρ : ℝ} (h₀ : 0 < c₀) (hs : 0 < c₁) (hm : 1 ≤ M)
    (hL : 0 ≤ L) (hr : 0 < ρ) :
    ∃ P : Budget s, P.b = b ∧ P.k = k ∧ P.l = l ∧ P.A = A ∧
      P.c₀ = c₀ ∧ P.c₁ = c₁ ∧ P.M = M ∧ P.L = L ∧ P.ρ = ρ ∧
      (∃ q : ℚ, (q : ℝ) = P.K) ∧ (∃ q : ℚ, (q : ℝ) = P.J) := by
  let t : ℝ := min (1/1000) ((1/4)^(s*b)/(26*L+1))
  have ht : 0 < t := by unfold t; positivity
  have slack : 26*L*t < (1/4)^(s*b) := by
    have h : t ≤ (1/4)^(s*b)/(26*L+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨J, hj⟩ := exists_nat_gt (max (1/c₁) (M/(c₁*t^k)))
  obtain ⟨K, hk⟩ := exists_nat_gt (3200*(M^2/(c₀*t^4*ρ)))
  have large := (div_lt_iff₀ hs).mp ((le_max_left _ _).trans_lt hj)
  have medium := (div_lt_iff₀ (by positivity : 0 < c₁*t^k)).mp
    ((le_max_right _ _).trans_lt hj)
  rw [← mul_assoc] at medium
  let P : Budget s := ⟨b,k,A,l,c₀,c₁,M,L,ρ,t,J,K,ha,hl,h₁,h₂,h₀,hs,hm,hL,hr,ht,
    min_le_left _ _,slack,large,medium,hk⟩
  exact ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨K,by simp [P]⟩,⟨J,by simp [P]⟩⟩

end Budget

namespace Site.Decoder
open Host
variable {r ι : Type} [Fintype r] [Fintype ι] [Nonempty ι]
  {F : Decoder r} {g : (ι → ℝ) → r → ℝ}

/-- Input from approximation of the decoded polynomial by real data law
parameters. This makes no reference to intervals in the observed law,
error propagation, penalties, or the cone. -/
structure RealApprox (F : Decoder r) (g : (ι → ℝ) → r → ℝ) (n a : ℕ)
    (c L M : ℝ) : Prop where
  slots : 2 ≤ n
  positive : 0 < c
  constant : 0 ≤ L
  nonnegative : ∀ p, 0 ≤ F.Δ p
  bounded : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1/20) → ∀ j, |g u j| ≤ M
  lip : ∀ u w : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1/20) →
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ∀ d : ℝ, (∀ i, |u i - w i| ≤ d) →
    ∀ j, |g u j - g w j| ≤ L * d
  approximate : ∀ p τ, 0 < τ → τ ≤ 1 → F.Δ p ≤ c * τ^a →
    ∃ (u : ι → ℝ) (v : Fin n → ℝ), F.Model g p L τ u v

private theorem lower_radius {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1) :
    radius n 1 * ε^(2*n) ≤ radius n ε := by
  obtain ⟨_,h₁,h₂,h₃⟩ := radius_ok n (by norm_num : (0:ℝ) < 1)
  have h := pow_le_of_le_one hp.le hu (show 2*n ≠ 0 by omega)
  refine le_min ?_ (le_min ?_ ?_)
  · exact (mul_le_mul h₁ h (by positivity) (by norm_num)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ ε^(2*n))).trans_eq ?_
    unfold threshold
    rw [one_mul, mul_pow]
    ring
  exact (mul_le_mul h₃ (h.trans hu) (by positivity) (by positivity)).trans_eq (mul_one _)

variable {n a b A l : ℕ} {c L M : ℝ}

omit [Fintype r] [Nonempty ι] in
theorem RealApprox.choose (h : F.RealApprox g n a c L M)
    (ha : Fintype.card ι*b+2 ≤ A) (hl : Even l) (h₁ : A*4 ≤ l) (h₂ : A*(2*n*a) ≤ l) :
    ∃ P : Budget (Fintype.card ι), P.b = b ∧ P.l = l ∧ P.k = 2*n*a ∧ P.A = A ∧
      (∃ q : ℚ, (q : ℝ) = P.K) ∧ (∃ q : ℚ, (q : ℝ) = P.J) ∧
      F.Approximation P g n := by
  let c₁ := c * (radius n 1)^a
  let c₀ := min c₁ ((((1:ℝ)/10)^n/2)^2)
  let cap := max 1 (max gramCap (M+L))
  have hp := (radius_ok n (by norm_num : (0:ℝ)<1)).1
  have hc := h.positive
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.slots
  have hs : 0 < c₁ := by unfold c₁; positivity
  obtain ⟨P,hb,hk,hl',ha',hz,hs',hm,hd,hr,hK,hJ⟩ := Budget.calibrate ha hl h₁ h₂
    (by unfold c₀; positivity : 0 < c₀) hs (show 1 ≤ cap from le_max_left _ _)
    h.constant (by positivity : 0 < 1/(2*(n:ℝ)))
  refine ⟨P,hb,hl',hk,ha',hK,hJ,h.slots,hr.le,?_,?_,?_,h.nonnegative,?_,?_,?_⟩
  · rw [hz, hs']; exact min_le_left _ _
  · rw [hz]; exact min_le_right _ _
  · rw [hm]; exact (le_max_left _ _).trans (le_max_right _ _)
  · intro u hu j
    rw [hm,hd]
    exact (add_le_add_left (h.bounded u hu j) L).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [hd]; exact h.lip
  intro p ε hε hu hΔ
  rw [hd]
  obtain ⟨ht, ht', _⟩ := radius_ok n hε
  apply h.approximate p _ ht (by linarith)
  rw [hs',hk] at hΔ
  refine hΔ.trans ?_
  unfold c₁
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (lower_radius h.slots hε hu) a) hc.le

/-- Uniform upper construction. The only analytic decoder input is a
power-law approximation of polynomial quantities by real slot data. -/
theorem upper_construction (C : ProperCone ℝ (r → ℝ))
    (orthant : ∀ x : r → ℝ, (∀ i, 0 ≤ x i) → x ∈ C)
    (margin : ArithmeticMargin C b g) (h : F.RealApprox g n a c L M)
    (ha : Fintype.card ι*b+2 ≤ A) (hl : Even l) (h₁ : A*4 ≤ l) (h₂ : A*(2*n*a) ≤ l)
    {Z B e : ℕ} (wts : F.Weights n Z B)
    (cost : 16*n+22 ≤ e+1) (size : 16*n+18+2*(Z*l+B) ≤ e+1)
    (he : 16 ≤ (3 : ℝ)^e) :
    ∃ P : Budget (Fintype.card ι), P.b = b ∧ P.l = l ∧ P.k = 2*n*a ∧ P.A = A ∧
      (∀ (α : Type) [Fintype α] (G : Host α),
        F.value P G e ∈ C ∧ (F.value P G e ≠ 0 → F.value P G e ∈ interior (C : Set (r → ℝ)))) ∧
      ∃ R : r → Crown.Shape (e+1) → ℚ,
        ∀ (α : Type) [Fintype α] [Nonempty α] (H : Small.Graph α),
          imageVector R H = F.value P H.uniform e ∧ imageVector R H ∈ C ∧
          (imageVector R H ≠ 0 → imageVector R H ∈ interior (C : Set (r → ℝ))) := by
  obtain ⟨P,hb,hl',hk,ha',hK,hJ,reg⟩ := h.choose ha hl h₁ h₂
  rw [← hb] at margin
  rw [← hl'] at size
  exact ⟨P,hb,hl',hk,ha',fun _ _ G => cone_upper C orthant margin reg he G,
    tree_cone_upper C orthant margin reg wts cost size he hK hJ⟩

#print axioms Budget.calibrate
#print axioms RealApprox.choose
#print axioms upper_construction
end Site.Decoder
end TreeInequalities
