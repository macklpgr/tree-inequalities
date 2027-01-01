import Tests

/-! The rational tree matrix for the Section 7 statistic. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeInequalities.Site

/-- Square of the determinant with m₀ set to one. -/
def gram (p : Site) :=
  ((p.m 2 * p.m 4 - p.m 3 * p.m 3) -
    p.m 1 * (p.m 1 * p.m 4 - p.m 2 * p.m 3) +
    p.m 2 * (p.m 1 * p.m 3 - p.m 2 * p.m 2))^2

theorem gram_form : Form 18 gram := by
  have a := Form.moment 1
  have b := Form.moment 2
  have c := Form.moment 3
  have d := Form.moment 4
  exact ((((b.mul d).sub (c.mul c)).raise (by decide : 8 ≤ 9)).sub
    (a.mul ((a.mul d).sub (b.mul c))) |>.add
    (b.mul ((a.mul c).sub (b.mul b)))).pow 2

variable {r ι : Type} [Fintype r] [Fintype ι]
variable (P : Budget (Fintype.card ι))

/-- Local decoder data, before applying the path tests or reading integers. -/
structure Decoder (r : Type) where
  Δ : Site → ℝ
  root : Site → ℝ → ℝ
  z : Site → ℝ
  H : Site → r → ℝ

namespace Decoder
variable (F : Decoder r)

def D (p : Site) (a : ℝ) := F.Δ p + F.root p a ^ 2

def integrand (j : r) (p : Site) :=
  P.K * charge F.D p + gram p * P.localScore (F.Δ p)
    (Host.squareBudget fun i => F.z p ^ P.l * F.H p i) (F.z p) (F.H p j)

/-- N is the number of slots. Z and B bound the weights of z_s and h(z). -/
structure Weights (N Z B : ℕ) : Prop where
  defect : Form (16*N) F.Δ
  polynomial : Test (4*N) (fun p a _ => F.root p a)
  last : Form Z F.z
  score : ∀ j, Form B (fun p => F.H p j)

theorem integrand_form {N Z B E : ℕ} (w : F.Weights N Z B)
    (h₁ : 16*N+22 ≤ E) (h₂ : 16*N+18+2*(Z*P.l+B) ≤ E)
    (hK : ∃ q : ℚ, (q : ℝ) = P.K) (hJ : ∃ q : ℚ, (q : ℝ) = P.J) (j : r) :
    Form E (F.integrand P j) := by
  have k : Form 0 (fun _ => P.K) := by
    obtain ⟨q,hq⟩ := hK
    rw [← hq]
    exact Form.const q
  have l : Form 0 (fun _ => P.J) := by
    obtain ⟨q,hq⟩ := hJ
    rw [← hq]
    exact Form.const q
  have d : Test (16*N) (fun p a _ => F.D p a) :=
    (Test.lift w.defect).add (w.polynomial.sq.raise (by omega))
  have y (i : r) := (w.last.pow P.l).mul (w.score i)
  have sq : Form ((Z*P.l+B)*2) (fun p =>
      Host.squareBudget fun i => F.z p ^ P.l * F.H p i) := by
    have one : Form 0 (fun _ => 1) := by simpa using Form.const 1
    exact (one.raise (Nat.zero_le _)).add
      (Form.sum (f := fun i p => (F.z p ^ P.l * F.H p i)^2) fun i => (y i).pow 2)
  have a := (l.mul w.defect).mul sq
  have b := gram_form.mul (a.add ((y j).raise (by omega)))
  exact ((k.mul (charge_form d)).raise (by omega)).add (b.raise (by omega))

variable {α : Type} [Fintype α]
def atVertex (G : Host α) (x : α) : Site := ⟨α, inferInstance, G, x⟩

def value (G : Host α) (e : ℕ) := G.output P e (F.D ∘ atVertex G)
  (F.Δ ∘ atVertex G) (gram ∘ atVertex G) (F.z ∘ atVertex G) (F.H ∘ atVertex G)

theorem sum_eq (G : Host α) (e : ℕ) (j : r) :
    (∑ x, G.nu e x * F.integrand P j (atVertex G x)) = F.value P G e j := by
  unfold value Host.output Host.error integrand
  rw [mul_sum]
  simp only [mul_add, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

/-- The tree list depends on e alone. Taking N=4s, Z=4s and B=4sb
gives the two weight constraints used in the manuscript. -/
theorem matrix {N Z B e : ℕ} (w : F.Weights N Z B)
    (h₁ : 16*N+22 ≤ e+1) (h₂ : 16*N+18+2*(Z*P.l+B) ≤ e+1)
    (hK : ∃ q : ℚ, (q : ℝ) = P.K) (hJ : ∃ q : ℚ, (q : ℝ) = P.J) :
    ∃ A : r → Crown.Shape (e+1) → ℚ,
      ∀ (α : Type) [Fintype α] [Nonempty α] (H : Small.Graph α) (j : r),
        (∑ i, (A j i : ℝ) * (Crown.pattern i).t H) = F.value P H.uniform e j := by
  choose A hA using fun j => (F.integrand_form P w h₁ h₂ hK hJ j).compile
  exact ⟨A, fun α _ _ H j => (hA j α H).symm.trans (F.sum_eq P H.uniform e j)⟩

#print axioms matrix
end Decoder
end TreeInequalities.Site
