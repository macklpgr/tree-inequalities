import Discrepancy

/-! A quantitative test polynomial for one slot. Other slots may coincide
or be arbitrarily close. A gap between two scales controls its overshoot. -/
noncomputable section
open Finset
namespace TreeInequalities.Host
variable {σ : Type}

private theorem annulus {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (f : σ → ℝ) (s : Finset σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ε*(d^2)^s.card ≤ r ∧ r ≤ ε ∧
      ∀ i ∈ s, f i ≤ r ∨ r ≤ d * f i := by
  classical
  induction s using Finset.strongInductionOn generalizing ε with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, f i ≤ ε ∨ ε ≤ d * f i
    · exact ⟨ε, mul_le_of_le_one_right hε.le
        (pow_le_one₀ (by positivity) (by nlinarith)), le_rfl, h⟩
    push Not at h
    obtain ⟨i, hi, h₁, _⟩ := h
    obtain ⟨r, hl, hr, ok⟩ := ih (s.erase i) (erase_ssubset hi)
      (show 0 < ε*d^2 by positivity)
    refine ⟨r, ?_, hr.trans (mul_le_of_le_one_right hε.le (by nlinarith)), ?_⟩
    · have he : s.card = (s.erase i).card + 1 := (card_erase_add_one hi).symm
      rw [he, pow_succ', ← mul_assoc]
      exact hl
    intro j hj
    by_cases he : j = i
    · subst j
      right
      exact hr.trans ((mul_le_mul_of_nonneg_left (show d^2 ≤ d by nlinarith) hε.le).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₁.le hd.le))
    exact ok j (mem_erase.mpr ⟨he,hj⟩)

def shrink (n : ℕ) : ℝ := 1 / (2 * 2^(2*n))
theorem shrink_ok (n : ℕ) : 0 < shrink n ∧ shrink n ≤ 1 := by
  unfold shrink
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 2*n)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem growth {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (k : ℕ) :
    (1+d)^k ≤ 1 + (2^k-1)*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h : 0 ≤ (2:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith only [mul_nonneg h (show 0 ≤ d*(1-d) by nlinarith)]

private theorem growth_bound {n m : ℕ} (h : m ≤ n) : ((1+shrink n)^2)^m ≤ 3/2 := by
  obtain ⟨hd, hu⟩ := shrink_ok n
  rw [← pow_mul]
  refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+shrink n)
    (Nat.mul_le_mul_left 2 h)).trans ((growth hd hu _).trans ?_)
  have he : (2:ℝ)^(2*n)*shrink n = 1/2 := by unfold shrink; field_simp
  linarith

variable (v : σ → ℝ)
private theorem barrier_values (s : Finset σ) {w r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) {n : ℕ} (hn : s.card < n)
    (outside : ∀ i ∈ s, r ≤ shrink n * |w-v i|) :
    r^(2*n) ≤ barrier v s w r w ∧
      ∀ t, |t-w| ≤ r → barrier v s w r t ≤ 3/2 * barrier v s w r w := by
  have hd := (shrink_ok n).1
  have hu := (shrink_ok n).2
  have hw : barrier v s w r w = r^2 * factors v s w := by simp [barrier]
  rw [hw]
  constructor
  · have h : (r^2)^s.card ≤ factors v s w := by
      rw [← prod_const]
      apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
      intro i hi
      have h' := (outside i hi).trans (mul_le_of_le_one_left (abs_nonneg _) hu)
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le h' 2
    refine (pow_le_pow_of_le_one hr.le hr'
      (Nat.mul_le_mul_left 2 (show s.card + 1 ≤ n from hn))).trans ?_
    rw [pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  intro t ht
  have hp : factors v s t ≤ ((1+shrink n)^2)^s.card * factors v s w := by
    unfold factors
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro i hi
    have ha : |t-v i| ≤ (1 + shrink n) * |w-v i| := by
      have h := abs_sub_le t w (v i)
      linarith only [h, ht, outside i hi]
    have := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have h := hp.trans (mul_le_mul_of_nonneg_right (growth_bound hn.le) (factors_nn _ _ _))
  unfold barrier
  refine (mul_le_mul (sub_le_self _ (sq_nonneg _)) h (factors_nn _ _ _) (sq_nonneg _)).trans_eq ?_
  ring

variable [Fintype σ]

/-- Height and support estimates. Only the real slots enter this step. -/
theorem isolate (i : σ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (s : Finset σ) (r : ℝ), s.card < Fintype.card σ ∧ 0 < r ∧ r ≤ 1 ∧
      (ε * (shrink (Fintype.card σ)^2)^(Fintype.card σ))^(2*Fintype.card σ) ≤
        barrier v s (v i) r (v i) ∧
      (∀ j, 0 ≤ barrier v s (v i) r (v j)) ∧
      ∀ t, barrier v s (v i) r t ≤
        3/2 * barrier v s (v i) r (v i) * mark (|t-v i| ≤ ε) := by
  classical
  let n := Fintype.card σ
  obtain ⟨hd,hu⟩ := shrink_ok n
  obtain ⟨r, hl, hr, sep⟩ := annulus hd hu (fun j => |v i-v j|) univ hε
  rw [card_univ] at hl
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hl
  let s := univ.filter fun j => r < |v i-v j|
  have hs : s.card < n := by
    have h : s ⊂ univ := ⟨subset_univ _, fun h => by
      have he := (mem_filter.mp (h (mem_univ i))).2
      simp only [sub_self, abs_zero] at he
      exact rp.not_gt he⟩
    simpa [n] using card_lt_card h
  have ho (j) (hj : j ∈ s) := (sep j (mem_univ _)).resolve_left
    (not_le.mpr (mem_filter.mp hj).2)
  obtain ⟨low, hi⟩ := barrier_values v s rp (hr.trans hε') hs ho
  have hp := lt_of_lt_of_le (pow_pos rp (2*n)) low
  refine ⟨s,r,hs,rp,hr.trans hε', (pow_le_pow_left₀ (by positivity) hl _).trans low, ?_, ?_⟩
  · intro j
    by_cases h : |v i-v j| ≤ r
    · rw [abs_sub_comm] at h
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at h'
      exact mul_nonneg (sub_nonneg.mpr h') (factors_nn _ _ _)
    have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩
    have hz : factors v s (v j) = 0 := prod_eq_zero hj (by simp)
    simp [barrier, hz]
  intro t
  by_cases h : |t-v i| ≤ r
  · rw [mark_yes (h.trans hr), mul_one]
    exact hi t h
  have h' := pow_le_pow_left₀ rp.le (le_of_not_ge h) 2
  rw [sq_abs] at h'
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (factors_nn v s t)).trans
    (mul_nonneg (by positivity) (mark_nonneg _))

#print axioms isolate
end TreeInequalities.Host
