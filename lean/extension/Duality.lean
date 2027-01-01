import Assembly
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! The upper cone lemma, including actual interior membership. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities
variable {r : Type} [Fintype r] (C : ProperCone ℝ (r → ℝ))

def directions := {w : r → ℝ | Simplex w ∧ ∀ x ∈ C, 0 ≤ pair w x}

private theorem cont_pair : Continuous (fun p : (r → ℝ) × (r → ℝ) => pair p.1 p.2) := by
  unfold pair
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

theorem compact_directions : IsCompact (directions C) := by
  have box : IsCompact {w : r → ℝ | ∀ i, w i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply box.of_isClosed_subset
  · have eq : directions C =
        ((⋂ i, {w : r → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1}) ∩
          (⋂ x ∈ C, {w | 0 ≤ pair w x}) := by
      ext w
      simp only [directions, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr ⟨fun h => ⟨h.nn, h.total⟩, fun h => ⟨h.1,h.2⟩⟩ Iff.rfl
    rw [eq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact isClosed_biInter fun x _ => isClosed_le continuous_const
      (cont_pair.comp (continuous_id.prodMk (continuous_const (y := x))))
  intro w hw i
  exact ⟨hw.1.nn i, (single_le_sum (fun j _ => hw.1.nn j) (mem_univ i)).trans_eq hw.1.total⟩

theorem membership (orthant : ∀ x : r → ℝ, (∀ i, 0 ≤ x i) → x ∈ C)
    {y : r → ℝ} (h : ∀ w ∈ directions C, 0 ≤ pair w y) : y ∈ C := by
  by_contra hy
  obtain ⟨f,hf,neg⟩ := C.hyperplane_separation_point hy
  let a (i : r) := f (Pi.single i (1:ℝ))
  have nn (i) : 0 ≤ a i := by
    apply hf
    apply orthant
    intro j
    rw [Pi.single_apply]
    split <;> norm_num
  have eq (x : r → ℝ) : pair a x = f x := by
    have decomp : (∑ i, x i • (Pi.single i 1 : r → ℝ)) = x := by
      funext j
      simp [Pi.single_apply]
    conv_rhs => rw [← decomp, map_sum]
    unfold pair
    apply sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  let b := ∑ i, a i
  have hp : 0 < b := by
    refine (sum_nonneg (s := univ) fun i _ => nn i).lt_of_ne ?_
    intro hz
    have zero (i : r) := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp hz.symm i (mem_univ i)
    rw [← eq] at neg
    simp [pair, zero] at neg
  let w (i : r) := a i / b
  have proj (x) : pair w x = f x / b := by
    rw [← eq]
    simp only [pair, w, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hw : w ∈ directions C := by
    refine ⟨⟨fun i => div_nonneg (nn i) hp.le, ?_⟩, fun x hx => ?_⟩
    · simp only [w, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hp.ne'
    rw [proj]
    exact div_nonneg (hf x hx) hp.le
  have := h w hw
  rw [proj] at this
  exact (div_neg_of_neg_of_pos neg hp).not_ge this

theorem strict_interior (orthant : ∀ x : r → ℝ, (∀ i, 0 ≤ x i) → x ∈ C)
    {y : r → ℝ} (h : ∀ w ∈ directions C, 0 < pair w y) :
    y ∈ interior (C : Set (r → ℝ)) := by
  have op : IsOpen {p : (r → ℝ) × (r → ℝ) | 0 < pair p.1 p.2} :=
    isOpen_lt continuous_const cont_pair
  have sub : directions C ×ˢ ({y} : Set (r → ℝ)) ⊆
      {p : (r → ℝ) × (r → ℝ) | 0 < pair p.1 p.2} := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change z = y at hz
    subst z
    exact h w hw
  obtain ⟨u,v,_,hv,hu,hy,hs⟩ :=
    generalized_tube_lemma (compact_directions C) isCompact_singleton op sub
  refine mem_interior.mpr ⟨v, ?_, hv, hy rfl⟩
  intro z hz
  exact membership C orthant fun w hw => le_of_lt (hs (a := (w,z)) ⟨hu hw,hz⟩)

namespace Site.Decoder
variable {ι : Type} [Fintype ι] [Nonempty ι] {P : Budget (Fintype.card ι)}
  {F : Decoder r} {g : (ι → ℝ) → r → ℝ} {n : ℕ}

def ArithmeticMargin (b : ℕ) (g : (ι → ℝ) → r → ℝ) :=
  ∀ w ∈ directions C, ∀ m, (∏ i, recip m i)^b ≤ pair w (g (recip m))

theorem cone_upper (orthant : ∀ x : r → ℝ, (∀ i, 0 ≤ x i) → x ∈ C)
    (margin : ArithmeticMargin C P.b g) (h : F.Approximation P g n)
    {e : ℕ} (he : 16 ≤ (3 : ℝ)^e) {α : Type} [Fintype α] (G : Host α) :
    F.value P G e ∈ C ∧ (F.value P G e ≠ 0 → F.value P G e ∈ interior (C : Set (r → ℝ))) := by
  by_cases hz : F.value P G e = 0
  · exact ⟨hz.symm ▸ C.zero_mem, fun hn => (hn hz).elim⟩
  have hp := strict_interior C orthant (y := F.value P G e) fun w hw =>
    (h.upper G e he hw.1 (margin w hw)).resolve_left hz
  exact ⟨interior_subset hp, fun _ => hp⟩

theorem tree_cone_upper (orthant : ∀ x : r → ℝ, (∀ i, 0 ≤ x i) → x ∈ C)
    (margin : ArithmeticMargin C P.b g) (h : F.Approximation P g n)
    {Z B e : ℕ} (wts : F.Weights n Z B)
    (h₁ : 16*n+22 ≤ e+1) (h₂ : 16*n+18+2*(Z*P.l+B) ≤ e+1)
    (he : 16 ≤ (3 : ℝ)^e)
    (hK : ∃ q : ℚ, (q : ℝ) = P.K) (hJ : ∃ q : ℚ, (q : ℝ) = P.J) :
    ∃ A : r → Crown.Shape (e+1) → ℚ,
      ∀ (α : Type) [Fintype α] [Nonempty α] (H : Small.Graph α),
        imageVector A H = F.value P H.uniform e ∧ imageVector A H ∈ C ∧
        (imageVector A H ≠ 0 → imageVector A H ∈ interior (C : Set (r → ℝ))) := by
  obtain ⟨A,ha⟩ := F.matrix P wts h₁ h₂ hK hJ
  refine ⟨A, fun α _ _ H => ?_⟩
  have eq : imageVector A H = F.value P H.uniform e := funext (ha α H)
  rw [eq]
  exact ⟨rfl, cone_upper C orthant margin h he _⟩

#print axioms cone_upper
#print axioms tree_cone_upper
end Site.Decoder
end TreeInequalities
