import Size
import Criterion

/-! Transporting homomorphisms from short trees to double stars. -/

noncomputable section
namespace TreeInequalities.Small.Graph
open scoped Classical
variable {α β : Type} {G : Graph α} {x y : α} {A : α → Prop}

def Maps (G : Graph α) (H : Graph β) (f : α → β) :=
  ∀ u v, G.adj u v → H.adj (f u) (f v)

private theorem side_maps (tree : G.ShortTree) (H : Graph β) (f : α → β)
    (near : ∀ u, A u → u ≠ x → G.adj x u)
    (ok : ∀ u, A u → u ≠ x → H.adj (f x) (f u))
    {u v : α} (hu : A u) (hv : A v) (he : G.adj u v) : H.adj (f u) (f v) := by
  by_cases a : u = x
  · subst u
    exact ok v hv (fun h => G.irrefl x (h ▸ he))
  by_cases b : v = x
  · subst v
    exact H.symm (ok u hu a)
  exact (tree.no_triangle (near u hu a) (near v hv b) he).elim

theorem Centre.maps_iff (C : G.Centre x y A) (tree : G.ShortTree) (H : Graph β)
    (f : α → β) :
    G.Maps H f ↔ H.adj (f x) (f y) ∧
      (∀ u, A u → u ≠ x → H.adj (f x) (f u)) ∧
      (∀ v, ¬ A v → v ≠ y → H.adj (f y) (f v)) := by
  constructor
  · intro h
    exact ⟨h x y C.edge, fun u hu hn => h x u (C.nearLeft u hu hn),
      fun v hv hn => h y v (C.nearRight v hv hn)⟩
  rintro ⟨he, hl, hr⟩ u v huv
  by_cases hu : A u <;> by_cases hv : A v
  · exact side_maps tree H f C.nearLeft hl hu hv huv
  · obtain ⟨rfl, rfl⟩ := C.cross hu hv huv
    exact he
  · obtain ⟨rfl, rfl⟩ := C.cross hv hu (G.symm huv)
    exact H.symm he
  · exact side_maps tree H f C.nearRight hr hu hv huv

private theorem label_side {γ : Type} [Fintype γ] (a : γ) :
    ∃ i : ℕ, ∃ e : Option (Fin i) ≃ γ, e none = a := by
  let i := Fintype.card {b : γ // b ≠ a}
  let e : {e : Option (Fin i) ≃ γ // e none = a} :=
    (Equiv.optionSubtype a).symm (Fintype.equivFin _).symm
  exact ⟨i, e.val, e.property⟩

private theorem all_leaves {i : ℕ} (e : Option (Fin i) ≃ {u // A u})
    (hx : (e none).val = x) (P : α → Prop) :
    (∀ u, A u → u ≠ x → P u) ↔ ∀ a, P (e (some a)).val := by
  constructor
  · intro h a
    apply h _ (e (some a)).property
    intro he
    have := e.injective (Subtype.ext (he.trans hx.symm))
    contradiction
  intro h u hu hn
  obtain ⟨a, ha⟩ := e.surjective ⟨u, hu⟩
  cases a with
  | none => exact (hn ((congrArg Subtype.val ha).symm.trans hx)).elim
  | some a => simpa only [ha] using h a

variable [Fintype α]

/-- Ordinary homomorphism density for an arbitrary source graph. -/
def t (G : Graph α) (H : Graph β) [Fintype β] : ℝ :=
  (Fintype.card {f // G.Maps H f} : ℝ) / (Fintype.card β : ℝ) ^ Fintype.card α

/-- The two leaf counts work simultaneously for all hosts. -/
theorem ShortTree.reduce (tree : G.ShortTree) (edge : ∃ u v, G.adj u v) :
    ∃ i j : ℕ, i + j + 2 = Fintype.card α ∧
      ∀ (γ : Type) [Fintype γ] (H : Graph γ), G.t H = H.density i j := by
  obtain ⟨x, y, A, C⟩ := tree.centre edge
  obtain ⟨i, l, hl⟩ := label_side (⟨x, C.left⟩ : {u // A u})
  obtain ⟨j, r, hr⟩ := label_side (⟨y, C.right⟩ : {u // ¬ A u})
  let e : Vert i j ≃ α := (l.sumCongr r).trans (Equiv.sumCompl A)
  have hc := Fintype.card_congr e
  refine ⟨i, j, ?_, ?_⟩
  · simp only [Vert, Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
    omega
  intro γ _ H
  have he : ∀ f : α → γ, G.Maps H f ↔ H.Preserves (f ∘ e) := by
    intro f
    rw [C.maps_iff tree H, all_leaves l (congrArg Subtype.val hl),
      all_leaves r (congrArg Subtype.val hr)]
    change _ ↔ H.adj (f (l none).val) (f (r none).val) ∧
      (∀ a, H.adj (f (l none).val) (f (l (some a)).val)) ∧
      (∀ b, H.adj (f (r none).val) (f (r (some b)).val))
    rw [hl, hr]
  let maps : {f // G.Maps H f} ≃ {g : Vert i j → γ // H.Preserves g} :=
    (e.symm.arrowCongr (Equiv.refl γ)).subtypeEquiv he
  unfold t density hom
  rw [Fintype.card_congr maps, hc]

#print axioms ShortTree.reduce

end TreeInequalities.Small.Graph

namespace TreeInequalities.Small
open scoped Classical
variable {ι α : Type} [Fintype ι] [Fintype α]

/-- A nonempty edgeless connected source has density one. -/
theorem singleton_density {G : Graph α} (tree : G.ShortTree) [Nonempty α]
    (empty : ∀ u v, ¬ G.adj u v) {β : Type} [Fintype β] [Nonempty β]
    (H : Graph β) : G.t H = 1 := by
  have one : Fintype.card α = 1 := by
    obtain ⟨x⟩ := ‹Nonempty α›
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨x, fun u => ?_⟩
    obtain ⟨s, t, hs, ht, hx⟩ := tree.diameter u x
    exact (hs.resolve_right (empty _ _)).trans
      ((ht.resolve_right (empty _ _)).trans (hx.resolve_right (empty _ _)))
  let e : {f // G.Maps H f} ≃ (α → β) :=
    ⟨Subtype.val, fun f => ⟨f, fun u v h => (empty u v h).elim⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold Graph.t
  rw [Fintype.card_congr e, Fintype.card_fun, one, pow_one, pow_one]
  exact div_self (by positivity)

/-- Trees may have different vertex types. The common size is specified
by counting m+1 edges in both directions. The input coefficients can even be real. -/
theorem small_diameter {V : ι → Type} [∀ l, Fintype (V l)] {m : ℕ}
    (T : ∀ l, Graph (V l)) (c : ι → ℝ)
    (tree : ∀ l, (T l).ShortTree) (size : ∀ l, (T l).darts = 2 * (m + 1)) :
    ∃ F : Form ι m, F.c = c ∧
      (∀ (β : Type) [Fintype β] (H : Graph β), (∑ l, c l * (T l).t H) = F.densities H) ∧
      ((∀ (β : Type) [Fintype β] [Nonempty β] (H : Graph β), 0 ≤ ∑ l, c l * (T l).t H) ↔
        ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ ∑ l, c l * (T l).t (complete a b)) ∧
      ((∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ ∑ l, c l * (T l).t (complete a b)) ↔
        ∀ z : ℝ, 0 < z → 0 ≤ F.test z) := by
  have sizes (l : ι) := (tree l).of_size (size l)
  have edge (l : ι) := (sizes l).1
  obtain ⟨i, hi⟩ := Classical.skolem.mp (fun l => (tree l).reduce (edge l))
  obtain ⟨j, hj⟩ := Classical.skolem.mp hi
  have hsize (l : ι) : i l + j l = m :=
    Nat.add_right_cancel ((hj l).1.trans (sizes l).2)
  let F : Form ι m := ⟨c, i, j, hsize⟩
  have eq (β : Type) [Fintype β] (H : Graph β) :
      (∑ l, c l * (T l).t H) = F.densities H := by
    apply Finset.sum_congr rfl
    intro l _
    rw [(hj l).2 β H]
  refine ⟨F, rfl, eq, ?_⟩
  simp only [eq]
  exact F.criterion

#print axioms singleton_density
#print axioms small_diameter

end TreeInequalities.Small
