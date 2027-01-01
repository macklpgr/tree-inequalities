import Payment

/-! Section 7. Strict dual positivity for the vector statistic. -/
noncomputable section
open Finset
namespace TreeInequalities
variable {r : Type*} [Fintype r]

def pair (w v : r → ℝ) := ∑ j, w j * v j

structure Simplex (w : r → ℝ) : Prop where
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1

theorem Simplex.bounded {w : r → ℝ} (hw : Simplex w) {v : r → ℝ} {M : ℝ}
    (hv : ∀ j, |v j| ≤ M) : |pair w v| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, w j * M := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hw.nn j)]
      exact mul_le_mul_of_nonneg_left (hv j) (hw.nn j)
    _ = _ := by rw [← sum_mul, hw.total, one_mul]

namespace Host
variable {α ι : Type*} [Fintype α] [Fintype ι] (G : Host α)
variable (P : Budget (Fintype.card ι))

theorem rigidity (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) {D : α → ℝ → ℝ}
    (sep : Separation D P.c₀) (Δ V z B Q : α → ℝ) (g : (ι → ℝ) → ℝ)
    (loc : ∀ x, 0 < G.d x → G.Local P x (Δ x) (V x) (z x) (B x) (Q x) g)
    (margin : ∀ n, (∏ i, recip n i)^P.b ≤ g (recip n))
    (neg : P.K * G.error D e +
        ∑ x, G.nu e x * (V x * P.localScore (Δ x) (Q x) (z x) (B x)) ≤ 0) :
    G.error D e = 0 ∧ ∀ x, G.nu e x = 0 ∨ V x = 0 ∨ Δ x = 0 ∧ z x = 0 := by
  let a x := G.nu e x * (V x * P.localScore (Δ x) (Q x) (z x) (B x))
  let b x := G.nu e x * G.penalty P x (z x)
  have bn (x) : 0 ≤ b x := mul_nonneg (G.nu_nn _ _) (G.penalty_nn _ _ _)
  have dx (x) (h : G.nu e x ≠ 0) : 0 < G.d x := by
    refine (G.d_nn x).lt_of_ne ?_
    intro hz
    exact h (by simp [nu, ← hz])
  have pn (x) : 0 ≤ a x + P.rate * b x := by
    unfold a b
    by_cases h : G.nu e x = 0
    · simp [h]
    rw [mul_left_comm P.rate, ← mul_add]
    exact mul_nonneg (G.nu_nn _ _) (G.paid P (loc x (dx x h)) margin).1
  have tot : 0 ≤ (∑ x, a x) + P.rate * ∑ x, b x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_nonneg fun x _ => pn x
  have ht : ∑ x, b x ≤ 3200 * G.error D e := G.total_penalty P e he sep z
  change P.K * G.error D e + (∑ x, a x) ≤ 0 at neg
  have hz : G.error D e = 0 := by
    rcases (G.error_nn e sep).eq_or_lt with h | h
    · exact h.symm
    have hp : 3200 * P.rate < P.K := P.pay
    linarith only [tot, neg, mul_lt_mul_of_pos_right hp h, mul_le_mul_of_nonneg_left ht P.rate_pos.le]
  rw [hz, mul_zero] at ht neg
  have bz (x) : b x = 0 :=
    le_antisymm ((single_le_sum (fun i _ => bn i) (mem_univ x)).trans ht) (bn x)
  have an (x) : 0 ≤ a x := by simpa only [bz, mul_zero, add_zero] using pn x
  refine ⟨hz, fun x => ?_⟩
  by_cases h : G.nu e x = 0
  · exact .inl h
  right
  have hp := (G.nu_nn e x).lt_of_ne (Ne.symm h)
  have ha : a x ≤ 0 := (single_le_sum (fun i _ => an i) (mem_univ x)).trans
    (by simpa using neg)
  exact (G.paid P (loc x (dx x h)) margin).2 ((mul_eq_zero.mp (bz x)).resolve_left h)
    (nonpos_of_mul_nonpos_right ha hp)

def squareBudget (Y : r → ℝ) := 1 + ∑ j, Y j ^ 2

theorem square_one (Y : r → ℝ) : 1 ≤ squareBudget Y :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem square_dom (Y : r → ℝ) (j : r) : |Y j| ≤ squareBudget Y := by
  have h := single_le_sum (s := univ) (f := fun i => Y i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  unfold squareBudget
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (Y j - 1), sq_nonneg (Y j + 1)]

def output (e : ℕ) (D : α → ℝ → ℝ) (Δ V z : α → ℝ) (H : α → r → ℝ) (j : r) :=
  P.K * G.error D e + ∑ x, G.nu e x * (V x *
    P.localScore (Δ x) (squareBudget fun i => z x ^ P.l * H x i) (z x) (H x j))

theorem project (e : ℕ) (D : α → ℝ → ℝ) (Δ V z : α → ℝ) (H : α → r → ℝ)
    {w : r → ℝ} (hw : Simplex w) :
    pair w (G.output P e D Δ V z H) =
      P.K * G.error D e + ∑ x, G.nu e x * (V x *
        P.localScore (Δ x) (squareBudget fun i => z x ^ P.l * H x i) (z x) (pair w (H x))) := by
  unfold pair output
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul, hw.total, one_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  let Q := squareBudget fun i => z x ^ P.l * H x i
  have eq (j) : w j * (G.nu e x * (V x * P.localScore (Δ x) Q (z x) (H x j))) =
      G.nu e x * (V x * (w j * (P.J * Δ x * Q) + z x ^ P.l * (w j * H x j))) := by
    unfold Budget.localScore
    ring
  change (∑ j, w j * (G.nu e x * (V x * P.localScore (Δ x) Q (z x) (H x j)))) = _
  simp only [eq, ← mul_sum, sum_add_distrib, ← sum_mul, hw.total, one_mul]
  rfl

/-- The vector inputs needed from the decoder and polynomial bounds. -/
structure Regular (Δ V z : α → ℝ) (H : α → r → ℝ) (g : (ι → ℝ) → r → ℝ) : Prop where
  defect : ∀ x, 0 < G.d x → 0 ≤ Δ x
  gram : ∀ x, 0 < G.d x → 0 ≤ V x
  bounds : ∀ x, 0 < G.d x → Δ x < P.c₁ →
    |z x| ≤ 1/2 ∧ (∀ j, |H x j| ≤ P.M) ∧ V x ≤ P.M
  decode : ∀ x, 0 < G.d x → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Δ x ≤ P.c₁ * ε^P.k →
    ∃ u : ι → ℝ, G.Decoded P.ρ x (z x) ε u ∧
      ∀ v : ι → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) → ∀ d : ℝ,
        (∀ i, |u i - v i| ≤ d) → ∀ j, |H x j - g v j| ≤ P.L * (ε + d)

/-- Section 7, in dual form. Every nonzero output pairs strictly positively
with every normalized functional satisfying the arithmetic margin. -/
theorem strict_dual (e : ℕ) (he : 16 ≤ (3 : ℝ)^e) {D : α → ℝ → ℝ}
    (sep : Separation D P.c₀) {Δ V z : α → ℝ} {H : α → r → ℝ} {g : (ι → ℝ) → r → ℝ}
    (reg : G.Regular P Δ V z H g) {w : r → ℝ} (hw : Simplex w)
    (margin : ∀ n, (∏ i, recip n i)^P.b ≤ pair w (g (recip n))) :
    G.output P e D Δ V z H = 0 ∨ 0 < pair w (G.output P e D Δ V z H) := by
  rw [G.project P e D Δ V z H hw]
  apply or_iff_not_imp_right.mpr
  intro hn
  let Q x := squareBudget fun i => z x ^ P.l * H x i
  have loc (x) (hx : 0 < G.d x) :
      G.Local P x (Δ x) (V x) (z x) (pair w (H x)) (Q x) (fun v => pair w (g v)) := by
    refine ⟨reg.defect x hx, reg.gram x hx, square_one _, ?_, ?_, ?_⟩
    · have h := hw.bounded (square_dom fun i => z x ^ P.l * H x i)
      unfold pair at h ⊢
      rw [mul_sum]
      simpa only [mul_left_comm (z x ^ P.l)] using h
    · intro hd
      obtain ⟨hz, hb, hv⟩ := reg.bounds x hx hd
      exact ⟨hz, hw.bounded hb, hv⟩
    · intro ε hp hu hd
      obtain ⟨u, dec, close⟩ := reg.decode x hx ε hp hu hd
      refine ⟨u, dec, fun v hv d hd' => ?_⟩
      have h := hw.bounded (v := fun j => H x j - g v j) (close v hv d hd')
      simpa only [pair, mul_sub, sum_sub_distrib] using h
  obtain ⟨hz, zero⟩ := G.rigidity P e he sep Δ V z _ Q _ loc margin (le_of_not_gt hn)
  funext j
  unfold output
  rw [hz, mul_zero, zero_add]
  change (∑ x, _) = (0 : ℝ)
  apply sum_eq_zero
  intro x _
  rcases zero x with h | h | ⟨h, h'⟩
  · rw [h, zero_mul]
  · rw [h, zero_mul, mul_zero]
  simp [Budget.localScore, h, h', P.lpos.ne']

#print axioms rigidity
#print axioms strict_dual
end Host
end TreeInequalities
