import Tails

/-!
A second construction for the irregular growth question. The difference
series has terms 1/(a(a-1)). Fast steps here take the least admissible
denominator, since no upper bound on the resulting spikes is needed.
-/

noncomputable section
namespace Spikes
open Real Finset

/-- A block consists of k+1 through k+d, inclusive. -/
def harm (k d : ℕ) : ℝ := ∑ i ∈ range d, 1 / (((k+i : ℕ) : ℝ)+1)
def diff (k d : ℕ) : ℝ := 1 / (k : ℝ) - 1 / ((k+d : ℕ) : ℝ)

/-- The residual sums are x and x+y. The last denominator is at most D. -/
structure Ready (D : ℕ) (x y : ℝ) : Prop where
  start : 1 ≤ D
  xp : 0 < x
  xu : x ≤ 1/100
  yp : 0 < y
  sep : 10000*y ≤ x^2
  room : (D : ℝ)^2 * y < 1

variable {D k d : ℕ} {x y : ℝ}

theorem Ready.small (h : Ready D x y) : y ≤ 1/100000000 := by
  nlinarith [h.sep, h.xu, h.xp]

theorem Ready.tiny (h : Ready D x y) : y ≤ x/10000 := by
  nlinarith [h.sep, h.xu, h.xp]

theorem diff_sum (k d : ℕ) : diff k d = ∑ i ∈ range d,
    (1 / ((k+i : ℕ) : ℝ) - 1 / (((k+i : ℕ) : ℝ) + 1)) := by
  have he := sum_range_sub' (fun i : ℕ => 1 / ((k+i : ℕ) : ℝ)) d
  simpa only [Nat.add_zero, ← Nat.add_assoc, Nat.cast_succ, diff] using he.symm

theorem single (hk : 0 < k) : diff k 1 = 1 / (((k : ℝ)+1)*k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold diff
  rw [Nat.cast_succ]
  field_simp
  ring

theorem harm_bounds (hk : 0 < k) (d : ℕ) :
    (k : ℝ) * diff k d ≤ harm k d ∧ harm k d ≤ ((k+d : ℕ) : ℝ) * diff k d := by
  have aux (i : ℕ) :
      0 ≤ 1 / ((k+i : ℕ) : ℝ) - 1 / (((k+i : ℕ) : ℝ)+1) ∧
      1 / (((k+i : ℕ) : ℝ)+1) =
        ((k+i : ℕ) : ℝ) * (1 / ((k+i : ℕ) : ℝ) - 1 / (((k+i : ℕ) : ℝ)+1)) := by
    have h : 0 < ((k+i : ℕ) : ℝ) := by positivity
    constructor
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le h (by linarith))
    · field_simp
      ring
  unfold harm
  rw [diff_sum, mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k i))
      (aux i).1).trans_eq (aux i).2.symm
  · apply sum_le_sum
    intro i hi
    have hle : k+i ≤ k+d := Nat.add_le_add_left (mem_range.mp hi).le _
    exact (aux i).2.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (aux i).1)

def score (y : ℝ) := -log (4*y)

theorem Ready.score_pos (h : Ready D x y) : 0 < score y := by
  have hp := h.yp
  exact neg_pos.mpr (log_neg (by positivity) (by linarith [h.small]))

private theorem least (hy : 0 < y) : ∃ k : ℕ,
    1 < y*((k : ℝ)+1)*k ∧ y*(k : ℝ)*(k-1) ≤ 1 := by
  have hex : ∃ k : ℕ, 1 < y*((k : ℝ)+1)*k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1/y)
    have hky := (div_lt_iff₀ hy).mp hk
    refine ⟨k, ?_⟩
    nlinarith [mul_nonneg hy.le (sq_nonneg (k : ℝ))]
  let k := Nat.find hex
  have he : 1 < y*((k : ℝ)+1)*k := Nat.find_spec hex
  refine ⟨k, he, ?_⟩
  have hk : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz] at he
    norm_num at he
  have hprev : ¬ 1 < y*(((k-1 : ℕ) : ℝ)+1)*((k-1 : ℕ) : ℝ) :=
    Nat.find_min hex (m := k-1) (show k-1 < k by omega)
  rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at hprev
  exact le_of_not_gt hprev

private theorem score_step {a z : ℝ} (ha : 0 < a) (hy : 0 < y) (hz : 0 < z)
    (ha' : 1 < y*a^2) (hu : a*z ≤ 2*y) :
    3/2 * score y ≤ score z ∧ score y ≤ 2*log a := by
  have h₁ : 0 < 4*y := by positivity
  have h₂ : 0 < 4*z := by positivity
  have h₃ : (4*z)^2 ≤ (4*y)^3 := by
    have hsq := pow_le_pow_left₀ (by positivity) hu 2
    have hzy := mul_le_mul_of_nonneg_left hsq hy.le
    have hx := mul_le_mul_of_nonneg_right ha'.le (sq_nonneg z)
    linarith
  have hc := log_le_log (by positivity : 0 < (4*z)^2) h₃
  have hd := log_nonneg (show 1 ≤ 4*y*a^2 by linarith)
  rw [log_pow, log_pow] at hc
  rw [log_mul h₁.ne' (by positivity), log_pow] at hd
  norm_num at hc hd
  unfold score
  constructor <;> linarith


/-- The least denominator that leaves a strictly positive difference
residual increases the logarithmic score by at least a factor of 3/2. -/
theorem fast (h : Ready D x y) : ∃ k : ℕ, D ≤ k ∧
    Ready (k+1) (x-harm k 1) (y-diff k 1) ∧ x-harm k 1 ≤ x ∧
    3/2 * score y ≤ score (y-diff k 1) ∧ score y ≤ 2*log ((k+1 : ℕ) : ℝ) := by
  obtain ⟨k, hhi, hlo⟩ := least h.yp
  have hx := h.xp
  have hy := h.yp
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk : 10 ≤ (k : ℝ) := by
    by_contra! hsmall
    have e : ((k : ℝ)+1)*k ≤ 110 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left e hy.le, h.small]
  have hk' : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  let a := (k : ℝ)+1
  let z := y - 1/(a*k)
  have ha : 11 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have hhi' : 1 < y*a*(k : ℝ) := hhi
  have ha' : 1 < y*a^2 := by
    have hh : (k : ℝ) < a := by unfold a; linarith
    linarith [mul_lt_mul_of_pos_left hh (mul_pos hy ha0)]
  have hD : D ≤ k := by
    by_contra! hh
    have haD : a ≤ (D : ℝ) := by
      unfold a
      exact_mod_cast (show k+1 ≤ D by omega)
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0.le haD 2) hy.le, h.room]
  have hz : 0 < z := by
    unfold z
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hzu : a*z ≤ 2*y := by
    unfold z a
    field_simp
    linarith
  have hz4 : z ≤ y/4 := by nlinarith
  have hx1 : 1/a ≤ x/100 := by
    have hsq : 1 < (a*x/100)^2 := by
      linarith [mul_le_mul_of_nonneg_right h.sep (sq_nonneg a)]
    have he : 1 ≤ a*x/100 := by
      by_contra! h'
      nlinarith [mul_pos ha0 hx]
    rw [div_le_iff₀ ha0]
    linarith
  have hsec : 10000*z ≤ (x-1/a)^2 := by
    have hs : x/2 ≤ x-1/a := by linarith
    linarith [pow_le_pow_left₀ (by positivity) hs 2, h.sep]
  have hlast : a^2*z < 1 := by
    have hh : 2*a ≤ (k : ℝ)*(k-1)/2 := by
      unfold a
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hzu ha0.le, mul_le_mul_of_nonneg_left hh hy.le]
  have he : harm k 1 = 1/a := by simp [harm, a]
  refine ⟨k, hD, ?_⟩
  rw [he, single hk', Nat.cast_succ]
  refine ⟨⟨by omega, ?_, ?_, hz, hsec, by rw [Nat.cast_succ]; exact hlast⟩, ?_, score_step ha0 hy hz ha' hzu⟩
  · linarith
  · linarith [h.xu, one_div_pos.mpr ha0]
  · linarith [one_div_pos.mpr ha0]

end Spikes
