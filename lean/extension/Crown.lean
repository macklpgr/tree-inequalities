import Trees

/-! Concrete radius-two trees, with an arbitrary finite family of stars
hanging from the root. A branch with no leaves pads the degree. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities.Crown
open Small
variable {ι : Type} (j : ι → ℕ)

abbrev Twigs := ι ⊕ (Σ i, Fin (j i))
abbrev Vertex := Option (Twigs j)

def up : Twigs j → Vertex j
  | .inl _ => none
  | .inr ⟨i, _⟩ => some (.inl i)

def arc (x y : Vertex j) := ∃ a, x = up j a ∧ y = some a

private theorem noLoop (x : Vertex j) : ¬ arc j x x := by
  rintro ⟨i | ⟨i, a⟩, rfl, h⟩ <;> simp [up] at h

def tree : Graph (Vertex j) where
  adj x y := arc j x y ∨ arc j y x
  symm h := h.symm
  irrefl x h := h.elim (noLoop j x) (noLoop j x)

private theorem edge (a : Twigs j) : (tree j).adj (up j a) (some a) :=
  .inl ⟨a, rfl, rfl⟩

def step (x y : Vertex j) := x = y ∨ (tree j).adj x y

private theorem near (x : Vertex j) : ∃ u, step j none u ∧ step j u x := by
  rcases x with _ | (i | ⟨i,a⟩)
  · exact ⟨none, .inl rfl, .inl rfl⟩
  · exact ⟨none, .inl rfl, .inr (edge j (.inl i))⟩
  exact ⟨some (.inl i), .inr (edge j (.inl i)), .inr (edge j (.inr ⟨i,a⟩))⟩

private theorem back {x y} (h : step j x y) : step j y x :=
  h.imp Eq.symm (tree j).symm

theorem diameter (x y : Vertex j) :
    ∃ a b c, step j x a ∧ step j a b ∧ step j b c ∧ step j c y := by
  obtain ⟨a, ha, hx⟩ := near j x
  obtain ⟨c, hc, hy⟩ := near j y
  exact ⟨a, none, c, back j hx, back j ha, hc, hy⟩

private def branch (i : ι) : Vertex j → Prop
  | none => False
  | some (.inl k) => i = k
  | some (.inr ⟨k,_⟩) => i = k

private theorem bridge (a : Twigs j) : ∃ A, (tree j).Cut (up j a) (some a) A := by
  rcases a with i | ⟨i,t⟩
  · refine ⟨_, (show (tree j).Cut (some (.inl i)) none (branch j i) from ?_).flip⟩
    refine ⟨rfl, id, ?_⟩
    rintro u v hu hv (⟨k | ⟨k,b⟩, rfl, rfl⟩ | ⟨k | ⟨k,b⟩, rfl, rfl⟩)
    · exact False.elim hu
    · exact False.elim (hv hu)
    · change i = k at hu
      subst k
      exact ⟨rfl, rfl⟩
    exact False.elim (hv hu)
  refine ⟨_, (show (tree j).Cut (some (.inr ⟨i,t⟩)) (some (.inl i))
    (fun x => x = some (.inr ⟨i,t⟩)) from ?_).flip⟩
  refine ⟨rfl, by simp, ?_⟩
  rintro u v rfl _ (⟨k | ⟨k,b⟩, h, rfl⟩ | ⟨k, rfl, h⟩)
  · contradiction
  · simp [up] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem bridges {x y} (h : (tree j).adj x y) : ∃ A, (tree j).Cut x y A := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · exact bridge j a
  obtain ⟨_, h⟩ := bridge j a
  exact ⟨_, h.flip⟩

variable {α : Type} (H : Graph α)

abbrev Images (x : α) := ∀ i, Σ y : H.Nbr x, Fin (j i) → H.Nbr y.val

/-- Bijection on actual graph homomorphisms. -/
def splitMaps : {f // (tree j).Maps H f} ≃ Σ x, Images j H x where
  toFun f := ⟨f.val none, fun i => ⟨⟨f.val (some (.inl i)),
    f.property _ _ (edge j (.inl i))⟩, fun a => ⟨f.val (some (.inr ⟨i,a⟩)),
      f.property _ _ (edge j (.inr ⟨i,a⟩))⟩⟩⟩
  invFun z := ⟨fun v => match v with
    | none => z.1
    | some (.inl i) => (z.2 i).1.val
    | some (.inr ⟨i,a⟩) => ((z.2 i).2 a).val, by
      rintro x y (⟨i | ⟨i,a⟩, rfl, rfl⟩ | ⟨i | ⟨i,a⟩, rfl, rfl⟩)
      · exact (z.2 i).1.property
      · exact ((z.2 i).2 a).property
      · exact H.symm (z.2 i).1.property
      exact H.symm ((z.2 i).2 a).property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    rcases x with _ | (_ | ⟨_,_⟩) <;> rfl
  right_inv _ := rfl

variable [Fintype ι]
def weight := ∑ i, (j i + 1)

theorem size : Fintype.card (Vertex j) = weight j + 1 := by
  simp [Vertex, Twigs, weight, Fintype.card_sigma, sum_add_distrib, Nat.add_comm, Nat.add_assoc]

theorem darts : (tree j).darts = 2 * weight j := by
  let f (x y : Vertex j) : ℕ := if arc j x y then 1 else 0
  have row (y : Vertex j) : ∑ x, f x y = if y = none then 0 else 1 := by
    cases y with
    | none => simp [f, arc]
    | some a =>
      have eq (x) : arc j x (some a) ↔ x = up j a := by
        constructor
        · rintro ⟨b, rfl, h⟩
          cases h
          rfl
        exact fun h => ⟨a, h, rfl⟩
      simp [f, eq]
  have eq (x y) : (if (tree j).adj x y then 1 else 0) = f x y + f y x := by
    have anti : arc j x y → ¬ arc j y x := by
      rintro ⟨i | ⟨i,t⟩, rfl, rfl⟩ ⟨k | ⟨k,a⟩, h, h'⟩ <;> simp [up] at h h'
    by_cases h : arc j x y
    · simp [tree, f, h, anti h]
    simp [tree, f, h]
  have h : ∑ y, ∑ x, f x y = weight j := by
    have hc := size j
    rw [Fintype.card_option] at hc
    simpa [row, Fintype.sum_option] using Nat.add_right_cancel hc
  unfold Graph.darts
  simp only [eq, sum_add_distrib]
  rw [sum_comm, h, two_mul]

variable [Fintype α]
def fan (x : α) (n : ℕ) := ∑ y : H.Nbr x, H.deg y.val ^ n

theorem density : (tree j).t H =
    (∑ x, ∏ i, fan H x (j i)) / (Fintype.card α : ℝ) ^ (weight j + 1) := by
  unfold Graph.t
  let : DecidableEq (Vertex j) := fun a b => Classical.propDecidable (a = b)
  rw [Fintype.card_congr (splitMaps j H), size]
  simp only [Images, Fintype.card_sigma, Fintype.card_pi, prod_const, card_univ,
    Fintype.card_fin, fan, Graph.deg, Nat.cast_sum, Nat.cast_prod, Nat.cast_pow]

#print axioms diameter
#print axioms bridges
#print axioms darts
#print axioms density
end TreeInequalities.Crown
