import Centres

/-! Counting oriented edges by rooting the tree at one centre. -/
noncomputable section
namespace TreeInequalities.Small.Graph
open Finset
open scoped Classical
variable {α : Type} {G : Graph α} {x y : α} {A : α → Prop}

/-- Count every edge in both directions. -/
def darts (G : Graph α) [Fintype α] : ℕ :=
  ∑ u, ∑ v, if G.adj u v then 1 else 0

private def parent (A : α → Prop) (x y u : α) := if A u ∨ u = y then x else y

private theorem parent_adj (C : G.Centre x y A) {u : α} (hu : u ≠ x) :
    G.adj u (parent A x y u) := by
  unfold parent
  split
  next h =>
    rcases h with ha | rfl
    · exact G.symm (C.nearLeft _ ha hu)
    · exact G.symm C.edge
  next h =>
    push Not at h
    exact G.symm (C.nearRight _ h.1 h.2)

private theorem parent_cases (tree : G.ShortTree) (C : G.Centre x y A)
    {u v : α} (he : G.adj u v) :
    (u ≠ x ∧ v = parent A x y u) ∨ (v ≠ x ∧ u = parent A x y v) := by
  have hy : y ≠ x := fun h => G.irrefl x (h ▸ C.edge)
  have hn : u ≠ v := fun h => G.irrefl v (h ▸ he)
  by_cases hu : A u <;> by_cases hv : A v
  · by_cases h : u = x
    · exact Or.inr ⟨h ▸ hn.symm, by simp [parent, hv, h]⟩
    by_cases h' : v = x
    · exact Or.inl ⟨h, by simp [parent, hu, h']⟩
    exact (tree.no_triangle (C.nearLeft _ hu h) (C.nearLeft _ hv h') he).elim
  · obtain ⟨rfl, rfl⟩ := C.cross hu hv he
    exact Or.inr ⟨hy, by simp [parent]⟩
  · obtain ⟨rfl, rfl⟩ := C.cross hv hu (G.symm he)
    exact Or.inl ⟨hy, by simp [parent]⟩
  · have hux : u ≠ x := fun h => hu (h.symm ▸ C.left)
    have hvx : v ≠ x := fun h => hv (h.symm ▸ C.left)
    by_cases h : u = y
    · have h' : v ≠ y := h ▸ hn.symm
      exact Or.inr ⟨hvx, by simp [parent, hv, h', h]⟩
    by_cases h' : v = y
    · exact Or.inl ⟨hux, by simp [parent, hu, h, h']⟩
    exact (tree.no_triangle (C.nearRight _ hu h) (C.nearRight _ hv h') he).elim

variable [Fintype α]

theorem ShortTree.dart_count (tree : G.ShortTree) (edge : ∃ u v, G.adj u v) :
    G.darts + 2 = 2 * Fintype.card α := by
  obtain ⟨x, y, A, C⟩ := tree.centre edge
  let f (u v : α) : ℕ := if u ≠ x ∧ v = parent A x y u then 1 else 0
  have anti (u v : α) (h : u ≠ x ∧ v = parent A x y u)
      (k : v ≠ x ∧ u = parent A x y v) : False := by
    have eq : v = y := by
      by_contra hv
      have := h.2
      unfold parent at this
      split at this
      · exact k.1 this
      · exact hv this
    exact h.1 (by simpa [parent, eq] using k.2)
  have decomp (u v : α) : (if G.adj u v then 1 else 0) = f u v + f v u := by
    by_cases he : G.adj u v
    · rcases parent_cases tree C he with h | h
      · unfold f
        rw [ite_eq_left he, ite_eq_left h, ite_eq_right (anti u v h), add_zero]
      · unfold f
        rw [ite_eq_left he, ite_eq_left h, ite_eq_right (anti v u h), zero_add]
    have h : ¬ (u ≠ x ∧ v = parent A x y u) := by
      rintro ⟨hn, rfl⟩
      exact he (parent_adj C hn)
    have k : ¬ (v ≠ x ∧ u = parent A x y v) := by
      rintro ⟨hn, rfl⟩
      exact he (G.symm (parent_adj C hn))
    simp [he, f, h, k]
  have row (u : α) : (∑ v, f u v) + (if u = x then 1 else 0) = 1 := by
    by_cases hu : u = x <;> simp [f, hu]
  have tot : (∑ u, ∑ v, f u v) + 1 = Fintype.card α := by
    have h := sum_congr (s₁ := univ) rfl (fun u _ => row u)
    simpa [sum_add_distrib] using h
  unfold darts
  simp only [decomp, sum_add_distrib]
  rw [sum_comm (f := fun u v => f v u)]
  omega

theorem ShortTree.of_size (tree : G.ShortTree) {m : ℕ} (size : G.darts = 2 * (m + 1)) :
    (∃ u v, G.adj u v) ∧ Fintype.card α = m + 2 := by
  have edge : ∃ u v, G.adj u v := by
    by_contra! h
    have hz : G.darts = 0 := by simp [darts, h]
    omega
  have := tree.dart_count edge
  exact ⟨edge, by omega⟩

#print axioms ShortTree.dart_count
end TreeInequalities.Small.Graph
