import Margin

noncomputable section
open Finset
namespace TreeInequalities
namespace Budget
variable {s : ℕ} (P : Budget s)

def rate : ℝ := P.M^2 / (P.c₀ * P.t^4 * P.ρ)
def fee (z : ℝ) := P.c₀ * P.tol (cut z) ^ 4 * P.ρ
def localScore (Δ Q z B : ℝ) := P.J * Δ * Q + z^P.l * B

theorem rate_pos : 0 < P.rate := by
  have := P.sep
  have := P.pos
  have := P.mass
  have : 0 < P.M := by linarith [P.bound]
  unfold rate
  positivity

theorem fee_pos (z : ℝ) : 0 < P.fee z :=
  mul_pos (mul_pos P.sep (pow_pos (P.tol_ok (cut_ok z).1 (cut_ok z).2).1 4)) P.mass

private theorem cover {z B : ℝ} (hz : |z| ≤ 1/2) (hp : 0 < |z|) (hb : |B| ≤ P.M)
    {V : ℝ} (hv : 0 ≤ V) (hm : V ≤ P.M) :
    V * |z^P.l * B| ≤ P.rate * P.fee z := by
  have h := pow_le_pow_of_le_one hp.le (by linarith : |z| ≤ 1) P.path
  rw [abs_mul, abs_pow]
  refine (mul_le_mul hm (mul_le_mul h hb (abs_nonneg _) (by positivity))
    (by positivity) (by linarith [P.bound])).trans_eq ?_
  have h₀ := P.sep
  have ht := P.pos
  have hr := P.mass
  unfold rate fee tol cut
  rw [ite_eq_left ⟨hp, hz⟩, pow_mul]
  field_simp

/-- Pointwise dichotomy before summation. -/
theorem local_cases {z B Δ Q : ℝ} (hn : 0 ≤ Δ) (hq : 1 ≤ Q)
    (hy : |z^P.l * B| ≤ Q)
    (bounds : Δ < P.c₁ → |z| ≤ 1/2 ∧ |B| ≤ P.M) :
    0 < P.localScore Δ Q z B ∨ (Δ = 0 ∧ z = 0) ∨
    (Δ < P.c₁ ∧ 0 < |z| ∧ Δ ≤ P.c₁ * P.tol |z| ^ P.k) := by
  have hj := P.Jpos
  have hq' : 0 < Q := by linarith
  unfold localScore
  rcases le_or_gt P.c₁ Δ with hd | hd
  · left
    have h := mul_lt_mul_of_pos_right (P.large.trans_le (mul_le_mul_of_nonneg_left hd hj.le)) hq'
    linarith only [h, (abs_le.mp hy).1]
  obtain ⟨hz, hb⟩ := bounds hd
  rcases eq_or_ne z 0 with he | he
  · subst z
    rw [zero_pow P.lpos.ne', zero_mul, add_zero]
    rcases hn.eq_or_lt with ha | ha
    · exact .inr (.inl ⟨ha.symm, rfl⟩)
    exact .inl (by positivity)
  have hp := abs_pos.mpr he
  rcases le_or_gt Δ (P.c₁ * P.tol |z| ^ P.k) with ha | ha
  · exact .inr (.inr ⟨hd, hp, ha⟩)
  left
  have h : |z ^ P.l * B| < P.J * Δ * Q := by
    rw [abs_mul, abs_pow, mul_comm]
    calc
      _ ≤ P.M * |z|^(P.A*P.k) := mul_le_mul hb
        (pow_le_pow_of_le_one hp.le (by linarith) P.defect) (by positivity) (by linarith [P.bound])
      _ < P.J * P.c₁ * P.t^P.k * |z|^(P.A*P.k) :=
        mul_lt_mul_of_pos_right P.medium (by positivity)
      _ = P.J * (P.c₁ * P.tol |z| ^ P.k) := by unfold tol; rw [mul_pow, pow_mul]; ring
      _ ≤ P.J * Δ := mul_le_mul_of_nonneg_left ha.le hj.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
  linarith only [(abs_lt.mp h).1]
end Budget

namespace Host
open Budget
variable {α ι : Type*} [Fintype α] [Fintype ι] (G : Host α)
variable (P : Budget (Fintype.card ι))

def penalty (x : α) (z : ℝ) :=
  P.fee z * mark (G.Missed (cut z) (P.tol (cut z)) P.ρ x)

theorem penalty_nn (x : α) (z : ℝ) : 0 ≤ G.penalty P x z :=
  mul_nonneg (P.fee_pos _).le (mark_nonneg _)

theorem total_penalty (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) {D : α → ℝ → ℝ}
    (sep : Separation D P.c₀) (z : α → ℝ) :
    ∑ x, G.nu e x * G.penalty P x (z x) ≤ 3200 * G.error D e := by
  have h := G.variable_mass e he sep (fun x => cut (z x)) (fun x => P.tol (cut (z x)))
    P.ρ (fun x => cut_ok _) (fun x => P.tol_ok (cut_ok _).1 (cut_ok _).2)
  exact (le_mul_of_one_le_left (sum_nonneg fun x _ =>
    mul_nonneg (G.nu_nn e x) (G.penalty_nn P x (z x))) (by linarith : (1:ℝ) ≤ 3^e)).trans h

/-- The hypotheses on a single projected score. Stability is only used at
positive degree. No path, integer conclusion or sign at the vertex is assumed. -/
structure Local (x : α) (Δ V z B Q : ℝ) (g : (ι → ℝ) → ℝ) : Prop where
  defect : 0 ≤ Δ
  gram : 0 ≤ V
  one : 1 ≤ Q
  dominates : |z^P.l * B| ≤ Q
  bounds : Δ < P.c₁ → |z| ≤ 1/2 ∧ |B| ≤ P.M ∧ V ≤ P.M
  decode : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Δ ≤ P.c₁ * ε^P.k →
    ∃ u : ι → ℝ, G.Decoded P.ρ x z ε u ∧
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ∀ r : ℝ,
        (∀ i, |u i - w i| ≤ r) → |B - g w| ≤ P.L * (ε + r)

theorem paid {x : α} {Δ V z B Q : ℝ} {g : (ι → ℝ) → ℝ}
    (loc : G.Local P x Δ V z B Q g)
    (margin : ∀ n, (∏ i, recip n i)^P.b ≤ g (recip n)) :
    0 ≤ V * P.localScore Δ Q z B + P.rate * G.penalty P x z ∧
      (G.penalty P x z = 0 → V * P.localScore Δ Q z B ≤ 0 → V = 0 ∨ Δ = 0 ∧ z = 0) := by
  have hpen := mul_nonneg P.rate_pos.le (G.penalty_nn P x z)
  have hv := loc.gram
  have hd := loc.defect
  have hj := P.Jpos
  have hq : 0 < Q := by linarith [loc.one]
  by_cases vp : V = 0
  · simp [vp, hpen]
  have vpos := hv.lt_of_ne (Ne.symm vp)
  by_cases pos : 0 < P.localScore Δ Q z B
  · have h := mul_pos vpos pos
    exact ⟨add_nonneg h.le hpen, fun _ hn => (h.not_ge hn).elim⟩
  rcases (P.local_cases hd loc.one loc.dominates
    (fun h => ⟨(loc.bounds h).1, (loc.bounds h).2.1⟩)).resolve_left pos with zero | ⟨h, hp, hs⟩
  · refine ⟨?_, fun _ _ => .inr zero⟩
    unfold localScore
    rw [zero.1, zero.2, zero_pow P.lpos.ne', mul_zero, zero_mul, zero_mul,
      add_zero, mul_zero, zero_add]
    exact mul_nonneg P.rate_pos.le (G.penalty_nn P x 0)
  obtain ⟨hz, hb, hm⟩ := loc.bounds h
  obtain ⟨ht, ht'⟩ := P.tol_ok hp hz
  obtain ⟨u, hu, close⟩ := loc.decode _ ht (by nlinarith) hs
  have miss : G.Missed |z| (P.tol |z|) P.ρ x := by
    by_contra ok
    have hB := G.transfer P hp hz u hu g margin close ok
    apply pos
    unfold localScore
    rw [← P.even.pow_abs]
    positivity
  have eq : G.penalty P x z = P.fee z := by
    unfold penalty
    rw [show cut z = |z| from ite_eq_left ⟨hp, hz⟩, mark_yes miss, mul_one]
  rw [eq]
  refine ⟨?_, fun hz => ((P.fee_pos z).ne' hz).elim⟩
  unfold localScore
  have ha := P.cover hz hp hb hv hm
  have hn : 0 ≤ V * (P.J * Δ * Q) := by positivity
  linarith only [ha, hn, mul_le_mul_of_nonneg_left (neg_le_abs (z^P.l * B)) hv]

end Host
end TreeInequalities
