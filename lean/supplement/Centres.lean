import DoubleStars

/-! Locating a central edge using the bridge characterization of trees. -/

namespace TreeInequalities.Small.Graph
variable {α : Type} {G : Graph α} {x y : α}

/-- A cut crossed only by the specified edge. -/
structure Cut (G : Graph α) (x y : α) (A : α → Prop) : Prop where
  left : A x
  right : ¬ A y
  cross : ∀ {u v}, A u → ¬ A v → G.adj u v → u = x ∧ v = y

/-- Connectivity and the diameter bound are combined. Repetitions pad
a path shorter than three. The second clause says every edge is a bridge. -/
structure ShortTree (G : Graph α) : Prop where
  diameter : ∀ u v, ∃ s t, (u = s ∨ G.adj u s) ∧ (s = t ∨ G.adj s t) ∧
    (t = v ∨ G.adj t v)
  bridges : ∀ {u v}, G.adj u v → ∃ A, G.Cut u v A

variable {A : α → Prop}

theorem Cut.flip (cut : G.Cut x y A) : G.Cut y x (fun z => ¬ A z) where
  left := cut.right
  right := not_not.mpr cut.left
  cross hu hv h := (cut.cross (not_not.mp hv) hu (G.symm h)).symm

theorem Cut.step (cut : G.Cut x y A) {u v : α} (hu : A u) (hv : ¬ A v)
    (h : u = v ∨ G.adj u v) : u = x ∧ v = y := by
  rcases h with rfl | he
  · exact (hv hu).elim
  · exact cut.cross hu hv he

/-- Starting two or more steps from x leaves just one step to cross. -/
theorem Cut.far (cut : G.Cut x y A) (tree : G.ShortTree) {u v : α}
    (hu : A u) (hne : u ≠ x) (hfar : ¬ G.adj x u) (hv : ¬ A v) :
    v = y ∧ ∃ s, G.adj x s ∧ G.adj s u := by
  obtain ⟨s, t, h₁, h₂, h₃⟩ := tree.diameter u v
  have hs : A s := by
    by_contra hn
    exact hne (cut.step hu hn h₁).1
  have hsx : s ≠ x := by
    rintro rfl
    exact h₁.elim hne (fun h => hfar (G.symm h))
  have ht : A t := by
    by_contra hn
    exact hsx (cut.step hs hn h₂).1
  obtain ⟨rfl, hvy⟩ := cut.step ht hv h₃
  have hst := h₂.resolve_left hsx
  exact ⟨hvy, s, G.symm hst, G.symm (h₁.resolve_left (by
    intro he
    subst u
    exact hfar (G.symm hst)))⟩

def Branches (G : Graph α) (x y : α) :=
  ∃ u v, G.adj x u ∧ u ≠ y ∧ G.adj y v ∧ v ≠ x

private theorem close_side (tree : G.ShortTree) (cut : G.Cut x y A)
    (edge : G.adj x y) (best : (∃ i j, G.adj i j ∧ G.Branches i j) → G.Branches x y)
    (u : α) (hu : A u) (hne : u ≠ x) : G.adj x u := by
  by_contra hf
  obtain ⟨_, s, hxs, hsu⟩ := cut.far tree hu hne hf cut.right
  have hsy : y ≠ s := by
    rintro rfl
    exact hne (cut.cross hu cut.right (G.symm hsu)).1
  obtain ⟨_, v, _, _, hyv, hv⟩ := best ⟨x, s, hxs, y, u, edge, hsy, hsu, hne⟩
  have hout : ¬ A v := fun h => hv (cut.cross h cut.right (G.symm hyv)).1
  have eq := (cut.far tree hu hne hf hout).1
  subst v
  exact G.irrefl y hyv

structure Centre (G : Graph α) (x y : α) (A : α → Prop) : Prop extends G.Cut x y A where
  edge : G.adj x y
  nearLeft : ∀ u, A u → u ≠ x → G.adj x u
  nearRight : ∀ v, ¬ A v → v ≠ y → G.adj y v

theorem ShortTree.centre (tree : G.ShortTree) (edge : ∃ i j, G.adj i j) :
    ∃ x y A, G.Centre x y A := by
  have pick : ∃ x y, G.adj x y ∧
      ((∃ i j, G.adj i j ∧ G.Branches i j) → G.Branches x y) := by
    by_cases h : ∃ i j, G.adj i j ∧ G.Branches i j
    · obtain ⟨x, y, he, hb⟩ := h
      exact ⟨x, y, he, fun _ => hb⟩
    obtain ⟨x, y, he⟩ := edge
    exact ⟨x, y, he, fun b => (h b).elim⟩
  obtain ⟨x, y, he, best⟩ := pick
  obtain ⟨A, cut⟩ := tree.bridges he
  refine ⟨x, y, A, cut, he, close_side tree cut he best, close_side tree cut.flip (G.symm he) ?_⟩
  intro b
  obtain ⟨u, v, hu, hu', hv, hv'⟩ := best b
  exact ⟨v, u, hv, hv', hu, hu'⟩

theorem ShortTree.no_triangle (tree : G.ShortTree) {u v : α}
    (hu : G.adj x u) (hv : G.adj x v) : ¬ G.adj u v := by
  obtain ⟨A, cut⟩ := tree.bridges hu
  intro h
  by_cases ha : A v
  · have eq := (cut.cross ha cut.right (G.symm h)).1
    subst v
    exact G.irrefl x hv
  · have eq := (cut.cross cut.left ha hv).2
    subst v
    exact G.irrefl u h

#print axioms ShortTree.centre

end TreeInequalities.Small.Graph
