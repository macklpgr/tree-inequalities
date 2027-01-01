import DoubleStars
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Real

/-! The double-star criterion for Section 2. -/

noncomputable section
namespace TreeInequalities.Small
open Finset
open scoped Classical

/-- A finite family of double stars with m+1 edges. -/
structure Form (ι : Type) (m : ℕ) where
  c : ι → ℝ
  i : ι → ℕ
  j : ι → ℕ
  size : ∀ l, i l + j l = m

namespace Form
variable {ι α : Type} [Fintype ι] [Fintype α] {m : ℕ}
    (F : Form ι m) (G : Graph α)

def counts := ∑ l, F.c l * G.hom (F.i l) (F.j l)

def densities := ∑ l, F.c l * G.density (F.i l) (F.j l)

def raw (X Y : ℝ) := ∑ l, F.c l * (X ^ F.i l * Y ^ F.j l)

def sym (X Y : ℝ) := F.raw X Y + F.raw Y X

/-- Twice the polynomial f(z,1) of the paper. -/
def test (z : ℝ) := F.sym z 1

theorem normalize : F.densities G = F.counts G / (Fintype.card α : ℝ)^(m + 2) := by
  unfold densities counts Graph.density
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro l _
  have h : Fintype.card (Vert (F.i l) (F.j l)) = m + 2 := by
    simp only [Vert, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have he := F.size l
    omega
  rw [h, div_eq_mul_inv, mul_assoc]

theorem sign [Nonempty α] : 0 ≤ F.densities G ↔ 0 ≤ F.counts G := by
  rw [F.normalize, le_div_iff₀ (by positivity), zero_mul]

theorem counts_eq : F.counts G = G.edges F.raw := by
  simp only [counts, Graph.hom_eq, Graph.edges, raw, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : G.adj x y <;> simp [h]

theorem twice_counts : 2 * F.counts G = G.edges F.sym := by
  rw [two_mul, F.counts_eq, G.edges_flip F.raw]
  conv_lhs => rhs; rw [← G.edges_flip F.raw]
  unfold Graph.edges sym
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : G.adj x y <;> simp [h, add_comm]

theorem scale (X Y t : ℝ) : F.raw (X * t) (Y * t) = F.raw X Y * t^m := by
  unfold raw
  rw [sum_mul]
  apply sum_congr rfl
  intro l _
  have he : t^m = t ^ F.i l * t ^ F.j l :=
    (congrArg (fun n : ℕ => t^n) (F.size l).symm).trans (pow_add _ _ _)
  rw [he, mul_pow, mul_pow]
  ring

theorem homogeneous (X Y : ℝ) (hy : 0 < Y) :
    F.sym X Y = F.test (X / Y) * Y^m := by
  unfold test sym
  rw [add_mul, ← F.scale, ← F.scale, div_mul_cancel₀ _ hy.ne', one_mul]

theorem valid_of_test (h : ∀ z : ℝ, 0 < z → 0 ≤ F.test z) : 0 ≤ F.counts G := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 2)
  rw [F.twice_counts]
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  next hadj =>
    have hx := G.deg_pos hadj
    have hy := G.deg_pos (G.symm hadj)
    rw [F.homogeneous _ _ hy]
    exact mul_nonneg (h _ (div_pos hx hy)) (pow_nonneg hy.le _)
  next => exact le_rfl

theorem complete_counts (a b : ℕ) (hb : 0 < b) :
    F.counts (complete a b) = a * (b : ℝ) * (F.test (a / (b : ℝ)) * (b : ℝ)^m) := by
  rw [F.counts_eq, complete_edges, ← F.homogeneous _ _ (by positivity)]
  unfold sym
  rw [add_comm]

theorem continuous_test : Continuous F.test := by
  unfold test sym raw
  apply Continuous.add
  · apply continuous_finsetSum
    intro l _
    exact continuous_const.mul ((continuous_id.pow _).mul continuous_const)
  · apply continuous_finsetSum
    intro l _
    exact continuous_const.mul (continuous_const.mul (continuous_id.pow _))

theorem test_of_complete
    (h : ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ F.counts (complete a b)) :
    ∀ z : ℝ, 0 < z → 0 ≤ F.test z := by
  intro z hz
  by_contra! hneg
  have hopen : IsOpen {w : ℝ | F.test w < 0} := isOpen_lt F.continuous_test continuous_const
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds (show z ∈ {w : ℝ | F.test w < 0} from hneg))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
  have hqp : 0 < q := Rat.cast_pos.mp (hz.trans hq)
  have han := Rat.num_pos.mpr hqp
  have ha : 0 < q.num.toNat := by omega
  have hb := q.den_pos
  have hn : F.test (q : ℝ) < 0 := hsub ⟨hl.trans hq, hq'⟩
  have eq : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg han.le]
  rw [eq] at hn
  have hp := h _ _ ha hb
  rw [F.complete_counts _ _ hb] at hp
  exact (not_lt.mpr hp) (mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos hn (by positivity)))

/-- All three tests agree, for counts and for densities. -/
theorem criterion :
    ((∀ (β : Type) [Fintype β] [Nonempty β] (H : Graph β), 0 ≤ F.densities H) ↔
      ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ F.densities (complete a b)) ∧
    ((∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ F.densities (complete a b)) ↔
      ∀ z : ℝ, 0 < z → 0 ≤ F.test z) := by
  have suff : (∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ F.densities (complete a b)) →
      ∀ z : ℝ, 0 < z → 0 ≤ F.test z := by
    intro h
    apply F.test_of_complete
    intro a b ha hb
    have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
    exact (F.sign _).mp (h a b ha hb)
  refine ⟨⟨?_, ?_⟩, suff, ?_⟩
  · intro h a b ha _
    have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
    exact h _ _
  · intro h β _ _ H
    exact (F.sign H).mpr (F.valid_of_test H (suff h))
  · intro h a b ha _
    have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
    exact (F.sign _).mpr (F.valid_of_test _ h)

#print axioms normalize
#print axioms twice_counts
#print axioms complete_counts
#print axioms criterion

end Form
end TreeInequalities.Small
