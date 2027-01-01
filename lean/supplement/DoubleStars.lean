import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace TreeInequalities.Small
open Finset
open scoped Classical

/-- Finite simple undirected graphs. -/
structure Graph (α : Type) where
  adj : α → α → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- Each side has a centre (none) and a specified number of leaves. -/
abbrev Vert (i j : ℕ) := Option (Fin i) ⊕ Option (Fin j)

namespace Graph
variable {α : Type} (G : Graph α)

/-- Edge preservation for all three kinds of edges of a double star. -/
def Preserves {i j : ℕ} (f : Vert i j → α) : Prop :=
  G.adj (f (.inl none)) (f (.inr none)) ∧
  (∀ a, G.adj (f (.inl none)) (f (.inl (some a)))) ∧
  (∀ b, G.adj (f (.inr none)) (f (.inr (some b))))

abbrev Nbr (x : α) := {y // G.adj x y}

/-- First choose the image of the central oriented edge, then choose
all leaf images independently. Coincidences are allowed. -/
def decompose (i j : ℕ) :
    {f : Vert i j → α // G.Preserves f} ≃
      Σ x : α, Σ y : G.Nbr x, (Fin i → G.Nbr x) × (Fin j → G.Nbr y.val) where
  toFun f := ⟨f.val (.inl none), ⟨f.val (.inr none), f.property.1⟩,
    (fun a => ⟨f.val (.inl (some a)), f.property.2.1 a⟩),
    (fun b => ⟨f.val (.inr (some b)), f.property.2.2 b⟩)⟩
  invFun z := ⟨fun v => match v with
    | .inl none => z.1
    | .inr none => z.2.1.val
    | .inl (some a) => (z.2.2.1 a).val
    | .inr (some b) => (z.2.2.2 b).val,
    z.2.1.property, (fun a => (z.2.2.1 a).property), (fun b => (z.2.2.2 b).property)⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    rcases v with (_ | a) | (_ | b) <;> rfl
  right_inv _ := rfl

variable [Fintype α]

def deg (x : α) : ℝ := Fintype.card (G.Nbr x)

def hom (i j : ℕ) : ℝ := Fintype.card {f : Vert i j → α // G.Preserves f}

def density (i j : ℕ) : ℝ := G.hom i j / (Fintype.card α : ℝ) ^ Fintype.card (Vert i j)

def edges (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.adj x y then f (G.deg x) (G.deg y) else 0

private theorem sum_nbr (x : α) (f : α → ℝ) :
    ∑ y : G.Nbr x, f y.val = ∑ y, if G.adj x y then f y else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (G.adj x)]
  have h₁ (y : {y // G.adj x y}) :
      (if G.adj x y.val then f y.val else 0) = f y.val := ite_eq_left y.property
  have h₂ (y : {y // ¬ G.adj x y}) :
      (if G.adj x y.val then f y.val else 0) = 0 := ite_eq_right y.property
  simp only [h₁, h₂, sum_const_zero, add_zero]

theorem hom_eq (i j : ℕ) :
    G.hom i j = G.edges (fun X Y => X^i * Y^j) := by
  unfold hom edges
  rw [Fintype.card_congr (G.decompose i j)]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply sum_congr rfl
  intro x _
  exact G.sum_nbr x (fun y => G.deg x ^ i * G.deg y ^ j)

theorem deg_pos {x y : α} (h : G.adj x y) : 0 < G.deg x := by
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨y, h⟩⟩)

theorem edges_flip (f : ℝ → ℝ → ℝ) : G.edges f = G.edges (fun X Y => f Y X) := by
  unfold edges
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : G.adj x y
  · simp [h, G.symm h]
  · have hn : ¬ G.adj y x := fun hy => h (G.symm hy)
    simp [h, hn]

end Graph

/-- K_{a,b} on two disjoint finite sets. -/
def complete (a b : ℕ) : Graph (Fin a ⊕ Fin b) where
  adj x y := x.isLeft ≠ y.isLeft
  symm h := Ne.symm h
  irrefl _ := not_not.mpr rfl

theorem deg_left {a b : ℕ} (x : Fin a) :
    (complete a b).deg (.inl x) = b := by
  have eq := (complete a b).sum_nbr (.inl x) (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.sum_sum_type] at eq
  simpa [Graph.deg, complete] using eq

theorem deg_right {a b : ℕ} (y : Fin b) :
    (complete a b).deg (.inr y) = a := by
  have eq := (complete a b).sum_nbr (.inr y) (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.sum_sum_type] at eq
  simpa [Graph.deg, complete] using eq

theorem complete_edges (a b : ℕ) (f : ℝ → ℝ → ℝ) :
    (complete a b).edges f = a * (b : ℝ) * (f b a + f a b) := by
  unfold Graph.edges
  simp only [Fintype.sum_sum_type, deg_left, deg_right]
  simp [complete]
  ring

#print axioms Graph.hom_eq
#print axioms complete_edges

end TreeInequalities.Small
