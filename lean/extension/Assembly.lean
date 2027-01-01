import Model

/-! Assemble the real-slot argument, the path bound and the tree matrix. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities.Site.Decoder
open Host
variable {r ι : Type} [Fintype r] [Fintype ι] [Nonempty ι]
  {P : Budget (Fintype.card ι)} {F : Decoder r} {g : (ι → ℝ) → r → ℝ}
  {n : ℕ}

/-- Polynomial approximation input, uniform over the finite hosts.
The observed distribution is only tested against monomials. -/
structure Approximation (F : Decoder r) (P : Budget (Fintype.card ι))
    (g : (ι → ℝ) → r → ℝ) (n : ℕ) : Prop where
  slots : 2 ≤ n
  mass : P.ρ ≤ 1 / (2 * (n : ℝ))
  small : P.c₀ ≤ P.c₁
  lower : P.c₀ ≤ ((1/10)^n/2)^2
  cap : gramCap ≤ P.M
  nonnegative : ∀ p, 0 ≤ F.Δ p
  bounded : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1/20) → ∀ j, |g u j| + P.L ≤ P.M
  lip : ∀ u w : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1/20) →
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ∀ d : ℝ, (∀ i, |u i - w i| ≤ d) →
    ∀ j, |g u j - g w j| ≤ P.L * d
  approx : ∀ p ε, 0 < ε → ε ≤ 1 → F.Δ p ≤ P.c₁ * ε^P.k →
    ∃ (u : ι → ℝ) (v : Fin n → ℝ), F.Model g p P.L (radius n ε) u v

namespace Approximation
variable (h : F.Approximation P g n)
include h

omit [Fintype r] [Nonempty ι] in
theorem unit (p : Site) (hd : F.Δ p ≤ P.c₁) :
    ∃ (u : ι → ℝ) (v : Fin n → ℝ), F.Model g p P.L (radius n 1) u v :=
  h.approx p 1 (by norm_num) le_rfl (by simpa using hd)

variable {α : Type} [Fintype α] (G : Host α)

omit [Fintype r] [Nonempty ι] in
theorem separated : Separation (F.D ∘ atVertex G) P.c₀ := by
  refine ⟨P.sep, fun x a => add_nonneg (h.nonnegative _) (sq_nonneg _), ?_⟩
  intro x a ha
  let p := atVertex G x
  change P.c₀ ≤ F.Δ p + F.root p a ^ 2
  rcases le_or_gt (F.Δ p) P.c₁ with hd | hd
  · obtain ⟨_, _, model⟩ := h.unit p hd
    have ht := (radius_ok n (by norm_num : (0:ℝ)<1)).2.2.2
    have hl := model.root_lower (by rw [Fintype.card_fin]; exact ht) ha
    rw [Fintype.card_fin] at hl
    exact (h.lower.trans hl).trans (le_add_of_nonneg_left (h.nonnegative _))
  exact (h.small.trans hd.le).trans (le_add_of_nonneg_right (sq_nonneg _))

omit [Fintype r] in
theorem bounds (p : Site) (hd : F.Δ p ≤ P.c₁) :
    |F.z p| ≤ 1/2 ∧ (∀ j, |F.H p j| ≤ P.M) ∧ gram p ≤ P.M := by
  obtain ⟨u, v, model⟩ := h.unit p hd
  have ht := (radius_ok n (by norm_num : (0:ℝ)<1)).2.1
  have ht' : radius n 1 ≤ 1 := by linarith
  refine ⟨?_, ?_, (gram_bound (model.moment_bound ht' (by simpa using h.slots))).trans h.cap⟩
  · have hn := prod_nonneg (s := univ) (f := u) (fun i _ => (model.rangeU i).1)
    have hu := prod_le_prod₀ (s := univ) (f := u) (g := fun _ => (1:ℝ)/20)
      (fun i _ => (model.rangeU i).1) (fun i _ => (model.rangeU i).2)
    rw [prod_const, card_univ] at hu
    have hu' := hu.trans (pow_le_of_le_one (by norm_num) (by norm_num)
      Fintype.card_pos.ne')
    obtain ⟨hl,hr⟩ := abs_le.mp model.last
    apply abs_le.mpr
    constructor <;> linarith
  intro j
  have hv := abs_sub_abs_le_abs_sub (F.H p j) (g u j)
  have ht'' := mul_le_of_le_one_right P.lip ht'
  linarith only [hv, ht'', model.value j, h.bounded u model.rangeU j]

omit [Fintype r] in
theorem regular : G.Regular P (F.Δ ∘ atVertex G) (gram ∘ atVertex G)
    (F.z ∘ atVertex G) (F.H ∘ atVertex G) g := by
  refine ⟨fun _ _ => h.nonnegative _, fun _ _ => sq_nonneg _,
    fun x _ hd => h.bounds (atVertex G x) hd.le, ?_⟩
  intro x _ ε hε hu hd
  obtain ⟨u, v, a⟩ := h.approx (atVertex G x) ε hε hu hd
  obtain ⟨_, ht, hm, _⟩ := radius_ok n hε
  have he : radius n ε ≤ ε := by linarith
  have near : G.MomentsNear x v (threshold (Fintype.card (Fin n)) ε) := by
    intro k hk
    have hk' := a.moments k hk
    rw [Fintype.card_fin]
    exact hk'.trans hm
  refine ⟨u, ⟨a.last.trans he, ?_⟩, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := a.large i
    have lower := G.slot_mass x v hε hu a.bounded near j
    rw [hj, Fintype.card_fin] at lower
    exact ⟨(a.rangeU i).1, (a.rangeU i).2, h.mass.trans lower⟩
  intro w hw d hclose j
  have hb := h.lip u w a.rangeU hw d hclose j
  have hc := a.value j
  change |F.H (atVertex G x) j - g w j| ≤ _
  rw [mul_add]
  exact (abs_sub_le _ (g u j) _).trans (add_le_add
    (hc.trans (mul_le_mul_of_nonneg_left he P.lip)) hb)

theorem upper (e : ℕ) (he : 16 ≤ (3 : ℝ)^e)
    {w : r → ℝ} (hw : Simplex w)
    (margin : ∀ m, (∏ i, recip m i)^P.b ≤ pair w (g (recip m))) :
    F.value P G e = 0 ∨ 0 < pair w (F.value P G e) :=
  G.strict_dual P e he (h.separated G) (h.regular G) hw margin

end Approximation

def imageVector {e : ℕ} (A : r → Crown.Shape (e+1) → ℚ)
    {α : Type} [Fintype α] (H : Small.Graph α) (j : r) :=
  ∑ i, (A j i : ℝ) * (Crown.pattern i).t H

/-- One matrix works for every graph and all normalized dual directions. -/
theorem tree_upper {Z B e : ℕ} (wts : F.Weights n Z B)
    (h₁ : 16*n+22 ≤ e+1) (h₂ : 16*n+18+2*(Z*P.l+B) ≤ e+1)
    (he : 16 ≤ (3 : ℝ)^e)
    (hK : ∃ q : ℚ, (q : ℝ) = P.K) (hJ : ∃ q : ℚ, (q : ℝ) = P.J)
    (h : F.Approximation P g n) :
    ∃ A : r → Crown.Shape (e+1) → ℚ,
      ∀ (α : Type) [Fintype α] [Nonempty α] (H : Small.Graph α),
        imageVector A H = F.value P H.uniform e ∧
        (imageVector A H = 0 ∨ ∀ w : r → ℝ, Simplex w →
          (∀ m, (∏ i, recip m i)^P.b ≤ pair w (g (recip m))) →
          0 < pair w (imageVector A H)) := by
  obtain ⟨A, ha⟩ := F.matrix P wts h₁ h₂ hK hJ
  refine ⟨A, fun α _ _ H => ?_⟩
  have eq : imageVector A H = F.value P H.uniform e := funext (ha α H)
  refine ⟨eq, ?_⟩
  rw [eq]
  exact or_iff_not_imp_left.mpr fun hn w hw hm =>
    (h.upper H.uniform e he hw hm).resolve_left hn

#print axioms Approximation.separated
#print axioms Approximation.regular
#print axioms Approximation.upper
#print axioms tree_upper
end TreeInequalities.Site.Decoder
