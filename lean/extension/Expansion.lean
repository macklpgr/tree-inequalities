import Moments

/-! A fixed finite dictionary indexed only by edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities
namespace Crown

abbrev Index (E : ℕ) := Σ n : Fin (E+1), Fin n.val → Fin (E+1)
def labels {E : ℕ} (i : Index E) (k : Fin i.1.val) := (i.2 k).val
abbrev Shape (E : ℕ) := {i : Index E // weight (labels i) = E}

variable {E : ℕ}
def pattern (i : Shape E) := tree (labels i.val)

theorem fixed_size (i : Shape E) :
    (pattern i).darts = 2 * E ∧ Fintype.card (Vertex (labels i.val)) = E+1 := by
  rw [pattern, darts, size, i.property]
  exact ⟨rfl, rfl⟩

theorem catalog {ι : Type} [Fintype ι] (j : ι → ℕ) (hw : weight j = E) :
    ∃ i : Shape E, ∀ (α : Type) [Fintype α] (H : Small.Graph α),
      (tree j).t H = (pattern i).t H := by
  have hn : Fintype.card ι ≤ E := by
    unfold weight at hw
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hw
    omega
  have hj (k) : j k < E+1 := by
    have h : j k + 1 ≤ weight j := single_le_sum (f := fun i => j i + 1)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
    omega
  let e := (Fintype.equivFin ι).symm
  let a : Index E := ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hn⟩, fun k => ⟨j (e k), hj _⟩⟩
  have h : weight (labels a) = E := by
    exact (Fintype.sum_equiv e (fun k => labels a k + 1) (fun k => j k + 1)
      (fun _ => rfl)).trans hw
  refine ⟨⟨a,h⟩, fun α _ H => ?_⟩
  change (tree j).t H = (tree (labels a)).t H
  rw [density, density, hw, h]
  congr 1
  apply sum_congr rfl
  intro x _
  exact (Fintype.prod_equiv e (fun k => fan H x (labels a k))
    (fun k => fan H x (j k)) (fun _ => rfl)).symm

end Crown

/-- A local expression can be evaluated on any rooted weighted host. -/
structure Site where
  α : Type
  fin : Fintype α
  G : @Host α fin
  x : α

namespace Site
def avg (p : Site) := @Host.avg p.α p.fin p.G p.x
def m (p : Site) (n : ℕ) := p.avg (fun t => t^n)

inductive Form (N : ℕ) : (Site → ℝ) → Prop where
  | mono {ι : Type} [Fintype ι] (j : ι → ℕ) (c : ℚ) (h : Crown.weight j ≤ N) :
      Form N (fun p => (c : ℝ) * ∏ i, p.m (j i))
  | add {f g} (a : Form N f) (b : Form N g) : Form N (fun p => f p + g p)

open Crown
variable {N M : ℕ} {f g : Site → ℝ}

theorem Form.raise (a : Form N f) (h : N ≤ M) : Form M f := by
  induction a with
  | mono j c hw => exact .mono j c (hw.trans h)
  | add _ _ ha hb => exact .add ha hb

theorem Form.mul (a : Form N f) (b : Form M g) : Form (N+M) (fun p => f p * g p) := by
  induction a with
  | add _ _ ha hb =>
    simp only [add_mul]
    exact .add ha hb
  | @mono ι _ i c hi =>
    induction b with
    | add _ _ ha hb =>
      simp only [mul_add]
      exact .add ha hb
    | @mono κ _ j d hj =>
      let k : ι ⊕ κ → ℕ := Sum.elim i j
      have hw : weight k ≤ N + M := by
        unfold weight
        rw [Fintype.sum_sum_type]
        exact Nat.add_le_add hi hj
      have h := Form.mono k (c*d) hw
      convert h using 1
      funext p
      rw [Fintype.prod_sum_type, Rat.cast_mul]
      change _ = (c : ℝ) * d * ((∏ x, p.m (i x)) * ∏ x, p.m (j x))
      ring

theorem Form.const (c : ℚ) : Form 0 (fun _ => (c : ℝ)) := by
  simpa using Form.mono (fun _ : Empty => 0) c (by simp [weight] : weight _ ≤ 0)

theorem Form.moment (j : ℕ) : Form (j+1) (fun p => p.m j) := by
  simpa using Form.mono (fun _ : Unit => j) 1 (by simp [weight] : weight _ ≤ j+1)

theorem Form.pow (a : Form N f) (k : ℕ) : Form (N*k) (fun p => f p ^ k) := by
  induction k with
  | zero => simpa using Form.const 1
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul a

/-- Every rational polynomial represented as a sum of monomials of
weighted degree ≤ E uses the same finite tree dictionary. -/
theorem Form.compile {e : ℕ} (a : Form (e+1) f) :
    ∃ c : Shape (e+1) → ℚ, ∀ (α : Type) [Fintype α] [Nonempty α] (H : Small.Graph α),
      (∑ x, H.uniform.nu e x * f ⟨α, inferInstance, H.uniform, x⟩) =
        ∑ i, (c i : ℝ) * (pattern i).t H := by
  induction a with
  | mono j c h =>
    obtain ⟨i, hi⟩ := catalog _ (pad_weight j _ h)
    refine ⟨fun k => if i = k then c else 0, fun α _ _ H => ?_⟩
    have eq := (monomial j H e h).trans (hi α H)
    rw [sum_eq_single i]
    · simp only [ite_true]
      rw [← eq, mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  | add _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    refine ⟨fun i => c i + d i, fun α _ _ H => ?_⟩
    simp only [Rat.cast_add, mul_add, add_mul, sum_add_distrib, hc α H, hd α H]

#print axioms Form.compile
end Site
end TreeInequalities
