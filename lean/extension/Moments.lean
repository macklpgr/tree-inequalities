import Crown
import Hosts

noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities
namespace Host
variable {α ι : Type} [Fintype α] (G : Host α)

def moment (x : α) (n : ℕ) := G.avg x (fun t => t^n)
def arm (x : α) (n : ℕ) := ∑ y, G.W x y * G.π y * G.d y ^ n

theorem arm_zero (x : α) : G.arm x 0 = G.d x := by simp [arm, d]

theorem arm_eq (x : α) (n : ℕ) :
    G.arm x n = G.d x ^ (n+1) * G.moment x n := by
  unfold arm moment avg
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  dsimp only [ratio, p]
  rcases (G.d_nn x).eq_or_lt with h | h
  · have hy : G.W x y * G.π y ≤ G.d x := single_le_sum
      (f := fun i => G.W x i * G.π i)
      (fun i _ => mul_nonneg (G.weight_nn x i) (G.mass_pos i).le) (mem_univ y)
    have hz := le_antisymm (hy.trans h.ge)
      (mul_nonneg (G.weight_nn x y) (G.mass_pos y).le)
    simp [hz]
  rw [div_pow, pow_succ]
  field_simp

variable [Fintype ι]

def radial (j : ι → ℕ) := ∑ x, G.π x * ∏ i, G.arm x (j i)

theorem radial_eq (j : ι → ℕ) (e : ℕ) (h : Crown.weight j = e+1) :
    G.radial j = ∑ x, G.nu e x * ∏ i, G.moment x (j i) := by
  apply sum_congr rfl
  intro x _
  simp only [arm_eq, prod_mul_distrib, prod_pow_eq_pow_sum, nu, mul_assoc]
  unfold Crown.weight at h
  rw [h]

theorem moment_zero (x : α) (h : 0 < G.d x) : G.moment x 0 = 1 := by
  simpa [moment, avg] using G.row x h

end Host
namespace Small.Graph
open Crown
variable {α ι : Type} [Fintype α] [Nonempty α] (H : Graph α)

def uniform : Host α where
  π _ := 1 / Fintype.card α
  W x y := if H.adj x y then 1 else 0
  mass_pos _ := by positivity
  mass_sum := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  weight_nn x y := by split <;> norm_num
  weight_le x y := by split <;> norm_num
  symm x y := by rw [show H.adj x y = H.adj y x from propext ⟨H.symm, H.symm⟩]

private theorem uniform_sum (x : α) (f : α → ℝ) :
    ∑ y, H.uniform.W x y * f y = ∑ y : H.Nbr x, f y.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (H.adj x)]
  have h₁ (y : {y // H.adj x y}) : H.uniform.W x y.val = 1 := ite_eq_left y.property
  have h₂ (y : {y // ¬ H.adj x y}) : H.uniform.W x y.val = 0 := ite_eq_right y.property
  simp only [h₁, h₂, one_mul, zero_mul, sum_const_zero, add_zero, Nbr]

theorem uniform_degree (x : α) : H.uniform.d x = H.deg x / Fintype.card α := by
  unfold Host.d
  rw [uniform_sum]
  simp [uniform, deg, div_eq_mul_inv]

theorem uniform_arm (x : α) (n : ℕ) :
    H.uniform.arm x n = fan H x n / (Fintype.card α : ℝ) ^ (n+1) := by
  unfold Host.arm fan
  simp only [mul_assoc]
  rw [uniform_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [uniform_degree, div_pow, pow_succ]
  change 1 / (Fintype.card α : ℝ) * _ = _
  field_simp

/-- Density of an explicit graph, normalized over *all* vertex maps. -/
theorem uniform_radial [Fintype ι] (j : ι → ℕ) :
    H.uniform.radial j = (tree j).t H := by
  rw [Crown.density, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [uniform_arm, prod_div_distrib, prod_pow_eq_pow_sum, weight]
  rw [pow_succ]
  change 1 / (Fintype.card α : ℝ) * _ = _
  field_simp

#print axioms uniform_radial
end Small.Graph

namespace Crown
open Small
variable {ι : Type} [Fintype ι] (j : ι → ℕ) (E : ℕ)

def padded : ι ⊕ Fin (E - weight j) → ℕ := Sum.elim j (fun _ => 0)

theorem pad_weight (h : weight j ≤ E) : weight (padded j E) = E := by
  unfold weight at *
  rw [Fintype.sum_sum_type]
  change (∑ i, (j i + 1)) + (∑ _ : Fin (E - weight j), (0 + 1 : ℕ)) = E
  simp only [zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_sub_of_le h

theorem pad_product (a : ℕ → ℝ) (ha : a 0 = 1) :
    ∏ i, a (padded j E i) = ∏ i, a (j i) := by
  simp [padded, Fintype.prod_sum_type, ha]

/-- The isolated-root case also works for an empty product of moments. -/
theorem monomial {α : Type} [Fintype α] [Nonempty α] (H : Graph α)
    (e : ℕ) (h : weight j ≤ e+1) :
    (∑ x, H.uniform.nu e x * ∏ i, H.uniform.moment x (j i)) =
      (tree (padded j (e+1))).t H := by
  rw [← H.uniform_radial, Host.radial_eq _ _ e (pad_weight j _ h)]
  apply sum_congr rfl
  intro x _
  rcases (H.uniform.d_nn x).eq_or_lt with hz | hp
  · simp [Host.nu, ← hz]
  rw [pad_product j _ _ (H.uniform.moment_zero x hp)]

#print axioms monomial
end Crown
end TreeInequalities
