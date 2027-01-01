import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace TreeInequalities

/-- The incoming and outgoing intervals in Section 5. -/
def InI (a : ℝ) : Prop := 1 / 6 ≤ a ∧ a ≤ 1 / 3

def InJ (t : ℝ) : Prop := 13 / 4 ≤ t ∧ t ≤ 23 / 4

def q (a t : ℝ) : ℝ := (5 * a - 1) * (t - 4) - (1 - 4 * a)

def phi (t : ℝ) : ℝ := (t - 7 / 2) * (11 / 2 - t)

def loss (a t : ℝ) : ℝ := (t - a)^2 * q a t ^ 2 * q t a ^ 2

def Allowed (η a t : ℝ) : Prop := InJ t ∧ |q a t| ≤ η

theorem reverse_mem {t : ℝ} (ht : InJ t) : InI (1 / t) := by
  obtain ⟨h₁, h₂⟩ := ht
  have hp : 0 < t := by linarith
  exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩

/-! A numerical path remembers only the ratios. The index counts moves
after the initial edge. A path of length zero still has a terminal test. -/

inductive Countdown (η : ℝ) : ℝ → ℕ → Prop where
  | stop {v} (h : |5 * (1 / (4 + v)) - 1| ≤ η) : Countdown η v 0
  | step {v w k} (h : Allowed η (1 / (4 + v)) (4 + w))
      (tail : Countdown η w k) : Countdown η v (k + 1)

private theorem move_error {η v w : ℝ} (hv : 0 < v) (hv' : v ≤ 2)
    (h : Allowed η (1 / (4 + v)) (4 + w)) :
    |w - (1 + w) * v| ≤ 6 * η := by
  have eq : w - (1 + w) * v = (4 + v) * q (1 / (4 + v)) (4 + w) := by
    unfold q
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos (by linarith : 0 < 4 + v)]
  exact mul_le_mul (by linarith) h.2 (abs_nonneg _) (by norm_num)

/-- A move from above the cutoff stays above it. Multiply the target by
`1+w` so the slack at the cutoff is quadratic in δ. -/
private theorem move_lower {δ η v w : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hs : η ≤ δ^2 / 1000) (hv : δ / 4 ≤ v) (hw : -3 / 4 ≤ w)
    (he : |w - (1 + w) * v| ≤ 6 * η) : δ / 4 ≤ w := by
  have hh := (abs_le.mp he).1
  have hm := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1 + w)
  by_contra! h
  have hl := mul_pos (sub_pos.mpr h) (by linarith : 0 < 1 - δ / 4)
  nlinarith only [hh, hm, hl, hs, sq_nonneg δ]

/-- Backwards comparison with the exact path. An error B on w costs
at most (B + 6η)/(1+w) on v. -/
private theorem pullback {η v w B n : ℝ} (hn : 0 < n)
    (hw : 0 < w) (budget : 6 * η ≤ w * B)
    (he : |w - (1 + w) * v| ≤ 6 * η) (ht : |w - 1 / n| ≤ B) :
    |v - 1 / (n + 1)| ≤ B := by
  have eq : (1 + w) * (v - 1 / (n + 1)) =
      n / (n + 1) * (w - 1 / n) - (w - (1 + w) * v) := by
    field_simp
    ring
  have hf : n / (n + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + w)
  rw [← abs_of_pos (by positivity : 0 < 1 + w)]
  rw [← abs_mul, eq, abs_of_pos (by positivity : 0 < 1 + w)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < n / (n + 1))]
  have hb := mul_le_mul_of_nonneg_right hf (abs_nonneg (w - 1 / n))
  linarith

theorem Countdown.accuracy {η δ v : ℝ} {k : ℕ} (path : Countdown η v k)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2) (hη : 0 ≤ η) (hs : η ≤ δ^2 / 1000)
    (hv : δ / 4 ≤ v) (hv' : v ≤ 2) :
    |v - 1 / ((k : ℝ) + 1)| ≤ 24 * η / δ := by
  induction path with
  | @stop v h =>
    have hp : 0 < 4 + v := by linarith
    have eq : 1 - v = (4 + v) * (5 * (1 / (4 + v)) - 1) := by
      field_simp
      ring
    rw [Nat.cast_zero, zero_add, div_one, abs_sub_comm, eq, abs_mul, abs_of_pos hp]
    calc
      _ ≤ 6 * η := mul_le_mul (by linarith) h (abs_nonneg _) (by norm_num)
      _ ≤ _ := (le_div_iff₀ hd).2 (by nlinarith)
  | @step v w k h _ ih =>
    have he := move_error (by linarith) hv' h
    obtain ⟨hl, hu⟩ := h.1
    have hw := move_lower hd hd' hs hv (by linarith) he
    rw [Nat.cast_add, Nat.cast_one]
    apply pullback (by positivity) (by linarith) _ he (ih hw (by linarith))
    calc
      6 * η = δ / 4 * (24 * η / δ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

#print axioms Countdown.accuracy

/-- Include the error in the initial slot. -/
theorem read_integer {δ η v u : ℝ} {k : ℕ} (path : Countdown η v k)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2) (hη : 0 ≤ η) (hs : η ≤ δ^2 / 1000)
    (hu : δ / 2 ≤ u) (hu' : u ≤ 1 / 20) (hv : |v - u| ≤ η) :
    |u - 1 / ((k : ℝ) + 1)| ≤ 25 * η / δ := by
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  have hsmall : η ≤ δ / 4 := by nlinarith
  have hp := path.accuracy hd hd' hη hs (by linarith) (by linarith)
  refine (abs_sub_le _ v _).trans ?_
  rw [abs_sub_comm u v]
  refine (add_le_add hv hp).trans ?_
  apply (le_div_iff₀ hd).2
  rw [add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

#print axioms read_integer

end TreeInequalities
