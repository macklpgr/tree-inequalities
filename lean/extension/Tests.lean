import Expansion
import Interior

/-! Weighted polynomials in moments and two free ratios. Integrating
a free ratio against the actual neighbour law costs at most one. -/
noncomputable section
open Finset
namespace TreeInequalities.Site

inductive Test (N : ℕ) : (Site → ℝ → ℝ → ℝ) → Prop where
  | term {M : ℕ} {f : Site → ℝ} (hf : Form M f) (i j : ℕ) (h : M+i+j ≤ N) :
      Test N (fun p a t => f p * a^i * t^j)
  | add {f g} (a : Test N f) (b : Test N g) : Test N (fun p x y => f p x y + g p x y)

variable {N M : ℕ}
theorem Form.sub {f g} (a : Form N f) (b : Form N g) :
    Form N (fun p => f p - g p) := by
  have h := (Form.const (-1)).mul b
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul, zero_add] at h
  simpa only [sub_eq_add_neg] using a.add h

theorem Form.sum {ι : Type} [Fintype ι] {f : ι → Site → ℝ} (a : ∀ i, Form N (f i)) :
    Form N (fun p => ∑ i, f i p) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const 0).raise (Nat.zero_le N)
  | @insert i s hi ih => simpa only [sum_insert hi] using (a i).add ih

namespace Test
variable {f g : Site → ℝ → ℝ → ℝ}

theorem lift {v : Site → ℝ} (h : Form N v) : Test N (fun p _ _ => v p) := by
  simpa using term h 0 0 (by omega : N+0+0 ≤ N)

theorem const (q : ℚ) : Test 0 (fun _ _ _ => (q : ℝ)) := lift (Form.const q)

theorem first : Test 1 (fun _ a _ => a) := by
  simpa using term (Form.const 1) 1 0 (by decide : 0+1+0 ≤ 1)

theorem second : Test 1 (fun _ _ t => t) := by
  simpa using term (Form.const 1) 0 1 (by decide : 0+0+1 ≤ 1)

theorem raise (h : Test N f) (le : N ≤ M) : Test M f := by
  induction h with
  | term hf i j hw => exact .term hf i j (hw.trans le)
  | add _ _ a b => exact .add a b

theorem mul (hf : Test N f) (hg : Test M g) :
    Test (N+M) (fun p x y => f p x y * g p x y) := by
  induction hf with
  | add _ _ a b =>
    simp only [add_mul]
    exact .add a b
  | term a i j hi =>
    induction hg with
    | add _ _ c d =>
      simp only [mul_add]
      exact .add c d
    | term b k l hk =>
      convert term (a.mul b) (i+k) (j+l) (by omega : _ ≤ N+M) using 1
      funext p x y
      rw [pow_add, pow_add]
      ring

theorem sub (a : Test N f) (b : Test N g) :
    Test N (fun p x y => f p x y - g p x y) := by
  have h := (const (-1)).mul b
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul, zero_add] at h
  simpa only [sub_eq_add_neg] using a.add h

theorem sq (a : Test N f) : Test (N+N) (fun p x y => f p x y ^ 2) := by
  simpa only [pow_two] using a.mul a

private theorem linear (p : Site) (f g : ℝ → ℝ) :
    p.avg (fun t => f t + g t) = p.avg f + p.avg g := by
  simp only [avg, Host.avg, mul_add, sum_add_distrib]

private theorem scale (p : Site) (c : ℝ) (j : ℕ) :
    p.avg (fun t => c * t^j) = c * p.m j := by
  unfold m avg Host.avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem integrate (h : Test N f) :
    Test (N+1) (fun p a _ => p.avg (f p a)) := by
  induction h with
  | term b i j hw =>
    convert term (b.mul (Form.moment j)) i 0 (by omega : _ ≤ N+1) using 1
    funext p a _
    rw [scale]
    ring
  | add _ _ a b =>
    simp only [linear]
    exact .add a b

theorem close (h : Test N f) :
    Form (N+1) (fun p => p.avg (fun a => f p a a)) := by
  induction h with
  | term b i j hw =>
    convert (b.mul (Form.moment (i+j))).raise (by omega : _ ≤ N+1) using 1
    funext p
    simp only [mul_assoc, ← pow_add, scale]
  | add _ _ a b =>
    simp only [linear]
    exact .add a b

private theorem one : Test 1 (fun _ _ _ => 1) := by
  simpa using (const 1).raise (Nat.zero_le 1)

private theorem four : Test 1 (fun _ _ _ => 4) := by
  exact (show Test 0 (fun _ _ _ => 4) by simpa using const 4).raise (by decide)

theorem q_form (a : Test 1 f) (b : Test 1 g) :
    Test 2 (fun p x y => q (f p x y) (g p x y)) := by
  have h5 : Test 0 (fun _ _ _ => 5) := by simpa using const 5
  have h4 : Test 0 (fun _ _ _ => 4) := by simpa using const 4
  exact (((h5.mul a).sub one).mul (b.sub four)).sub
    ((one.sub (h4.mul a)).raise (by decide))

theorem loss_form : Test 10 (fun _ a t => loss a t) :=
  (((second.sub first).sq.mul (q_form first second).sq).mul (q_form second first).sq)

theorem phi_form : Test 2 (fun _ _ t => phi t) := by
  have a : Test 1 (fun _ _ _ => 7/2) := by
    simpa using (const (7/2)).raise (Nat.zero_le 1)
  have b : Test 1 (fun _ _ _ => 11/2) := by
    simpa using (const (11/2)).raise (Nat.zero_le 1)
  exact (second.sub a).mul (b.sub second)

end Test

def S (p : Site) := @Host.S p.α p.fin p.G p.x
def U (p : Site) := @Host.U p.α p.fin p.G p.x
def charge (D : Site → ℝ → ℝ) (p : Site) :=
  p.avg (fun a => D p a * p.S a * (5*a-1)^2 * p.U a)

open Test
theorem S_form : Test 11 (fun p a _ => p.S a) :=
  (phi_form.integrate.sq.raise (by decide)).add loss_form.integrate

theorem U_form : Test 8 (fun p a _ => p.U a) := by
  have m₁ : Test 2 (fun p _ _ => p.avg (fun t => t)) := by
    simpa only [m, pow_one] using lift (Form.moment 1)
  have m₂ := lift (Form.moment 2)
  have h2 : Test 2 (fun _ _ _ => 2) := by simpa using (const 2).raise (Nat.zero_le 2)
  have h1 : Test 1 (fun _ _ _ => 1) := by simpa using (const 1).raise (Nat.zero_le 1)
  exact ((m₁.sub h2).sq.raise (by decide)).add ((first.sub h1).sq.mul
    ((first.raise (by decide : 1 ≤ 3)).sub (m₂.sub (m₁.raise (by decide)))).sq)

theorem charge_form {D : Site → ℝ → ℝ} (h : Test N (fun p a _ => D p a)) :
    Form (N+22) (charge D) := by
  have h5 : Test 0 (fun _ _ _ => 5) := by simpa using const 5
  have h1 : Test 1 (fun _ _ _ => 1) := by simpa using (const 1).raise (Nat.zero_le 1)
  exact (((h.mul S_form).mul ((h5.mul first).sub h1).sq).mul U_form).close

#print axioms charge_form
end TreeInequalities.Site
