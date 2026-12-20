import SpikeCore

/-!
A finite run of consecutive denominators consumes a definite fraction of
the remaining reciprocal sum. Its length is allowed to be very large.
-/

noncomputable section
namespace Spikes

variable {D k d : ℕ} {x y : ℝ}

private theorem choose_start (h : Ready D x y) :
    ∃ k : ℕ, D ≤ k ∧ x/4 ≤ (k : ℝ)*y ∧ (k : ℝ)*y ≤ x/3 ∧
      2 ≤ (k : ℝ)^2*y ∧ 2500 ≤ (k : ℝ)*x := by
  let k := ⌈x/(4*y)⌉₊
  have hx := h.xp
  have hy := h.yp
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlo : x/4 ≤ (k : ℝ)*y := by
    have := (div_le_iff₀ (by positivity : 0 < 4*y)).mp (Nat.le_ceil (x/(4*y)))
    unfold k
    linarith
  have hhi : (k : ℝ)*y ≤ x/3 := by
    have hh : (k : ℝ)-1 < x/(4*y) := by
      unfold k
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x/(4*y))]
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*y)).mp hh, h.tiny]
  have hmul : 2500 ≤ (k : ℝ)*x := by
    apply le_of_mul_le_mul_right _ hx
    linarith [mul_le_mul_of_nonneg_left h.sep hk]
  have hg : 2 ≤ (k : ℝ)^2*y := by
    linarith [mul_le_mul_of_nonneg_left hlo hk]
  have hd : D ≤ k := by
    by_contra! hlt
    have hl : (k : ℝ) ≤ D := by exact_mod_cast hlt.le
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hl 2) hy.le, h.room]
  exact ⟨k, hd, hlo, hhi, hg, hmul⟩

private theorem choose_end (h : Ready D x y) (hk : D ≤ k)
    (hu : (k : ℝ)*y ≤ x/3) (hg : 2 ≤ (k : ℝ)^2*y) :
    ∃ d : ℕ, 0 < d ∧ k+d ≤ 2*k ∧ 0 < y-diff k d ∧
      y-diff k d ≤ 1 / (((k+d : ℕ) : ℝ)*(((k+d : ℕ) : ℝ)+1)) := by
  have hk0 := h.start.trans hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let t := 1/(k : ℝ)-y
  have ht : 1/(2*(k : ℝ)) ≤ t := by
    unfold t
    field_simp
    linarith [h.xu]
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have htop : t < 1 / ((k : ℝ)+1) := by
    unfold t
    field_simp
    linarith [mul_pos hk' h.yp]
  have le : ⌈1/t⌉₊ ≤ 2*k := by
    rw [Nat.ceil_le]
    push_cast
    rw [div_le_iff₀ ht']
    linarith [(div_le_iff₀ (by positivity : 0 < 2*(k : ℝ))).mp ht]
  have lt : k+1 < ⌈1/t⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_succ, lt_div_iff₀ ht']
    linarith [(lt_div_iff₀ (by positivity : 0 < (k : ℝ)+1)).mp htop]
  let d := ⌈1/t⌉₊-(k+1)
  have he : k+d+1 = ⌈1/t⌉₊ := by unfold d; omega
  have hd : 0 < d := by omega
  let B := ((k+d : ℕ) : ℝ)
  have hB : 0 < B := by unfold B; positivity
  have h₁ : B < 1/t := Nat.lt_ceil.mp (by omega : k+d < ⌈1/t⌉₊)
  have h₂ : 1/t ≤ B+1 := by
    have hh := Nat.le_ceil (1/t)
    rw [← he, Nat.cast_succ] at hh
    exact hh
  have h₃ : t < 1/B := by
    rw [lt_div_iff₀ hB]
    linarith [(lt_div_iff₀ ht').mp h₁]
  have h₄ : 1/(B+1) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ht').mp h₂]
  have hh : y-diff k d = 1/B-t := by unfold diff B t; ring
  refine ⟨d, hd, by omega, ?_, ?_⟩
  · rw [hh]
    exact sub_pos.mpr h₃
  · rw [hh]
    change 1/B-t ≤ 1/(B*(B+1))
    have hj : 1/B-1/(B+1) = 1/(B*(B+1)) := by field_simp; ring
    linarith


theorem dense (h : Ready D x y) : ∃ k d : ℕ, D ≤ k ∧ 0 < d ∧
    Ready (k+d) (x-harm k d) (y-diff k d) ∧ x-harm k d ≤ (7/8)*x := by
  obtain ⟨k, hk, lo, hi, hg, hmul⟩ := choose_start h
  obtain ⟨d, hd, top, hz, hz'⟩ := choose_end h hk hi hg
  have hx := h.xp
  have hy := h.yp
  have hk0 := h.start.trans hk
  have hkp : 0 < k := by omega
  have kp : 0 < (k : ℝ) := by positivity
  let B := ((k+d : ℕ) : ℝ)
  let z := y-diff k d
  have hbk : (k : ℝ) ≤ B := by unfold B; exact_mod_cast Nat.le_add_right k d
  have hB := kp.trans_le hbk
  have hbu : B ≤ 2*(k : ℝ) := by unfold B; exact_mod_cast top
  have hroom : B^2*z < 1 := by
    have hu : z ≤ 1/(B*(B+1)) := hz'
    have hp : 0 < z := hz
    linarith [(le_div_iff₀ (by positivity : 0 < B*(B+1))).mp hu, mul_pos hB hp]
  have hhalf : z ≤ y/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hB)
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kp.le hbk 2) hy.le]
  obtain ⟨hl, hh⟩ := harm_bounds hkp d
  have hcost : harm k d ≤ 2*x/3 := by
    have hp : 0 < z := hz
    have hu := mul_le_mul_of_nonneg_right hbu hy.le
    have h₁ := mul_pos hB hp
    change harm k d ≤ B * diff k d at hh
    unfold z at h₁
    linarith
  have hsave : x/8 ≤ harm k d := by
    have hm := mul_le_mul_of_nonneg_left hhalf kp.le
    unfold z at hm
    linarith
  have hsep : 10000*z ≤ (x-harm k d)^2 := by
    have hdist : 100 ≤ B*(x-harm k d) := by
      have h₁ : x/3 ≤ x-harm k d := by linarith
      linarith [mul_le_mul hbk h₁ (by positivity) hB.le]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hB)
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hdist 2]
  refine ⟨k, d, hk, hd, ⟨by omega, ?_, ?_, hz, hsep, hroom⟩, ?_⟩
  · linarith
  · linarith [h.xu]
  · linarith

end Spikes
