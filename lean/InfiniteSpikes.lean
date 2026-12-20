import Prefixes

/-!
The infinite construction. A single sequence simultaneously has the two
prescribed rational sums and arbitrarily high spikes at every base below 3/2.
No upper estimate at base 3/2 is asserted for this particular sequence.
-/

noncomputable section
namespace Spikes
open Filter Real Finset
open scoped Topology

def chain : ℕ → Pref
  | 0 => start
  | k+1 => (stage k (chain k)).choose

theorem next_stage (k : ℕ) : Stage k (chain k) (chain (k+1)) :=
  (stage k (chain k)).choose_spec

theorem chain_ext {j k : ℕ} (hj : j ≤ k) : Ext (chain j) (chain k) := by
  induction k, hj using Nat.le_induction with
  | base => exact Ext.refl _
  | succ k _ ih => exact ih.trans (next_stage k).extends_prefix

theorem longer : StrictMono (fun k => (chain k).n) :=
  strictMono_nat_of_lt_succ fun k => (next_stage k).longer

theorem cover_index (i : ℕ) : i ≤ (chain i).n := longer.id_le i

def sequence (i : ℕ) := (chain (i+1)).a i

theorem fixed {i k : ℕ} (hi : i < (chain k).n) :
    sequence i = (chain k).a i := by
  rcases le_total (i+1) k with h|h
  · exact ((chain_ext h).eq i (lt_of_lt_of_le (Nat.lt_succ_self i) (cover_index _))).symm
  · exact (chain_ext h).eq i hi

theorem low (i : ℕ) : 2 ≤ sequence i :=
  (chain (i+1)).low i (lt_of_lt_of_le (Nat.lt_succ_self i) (cover_index _))

theorem increasing : StrictMono sequence := by
  intro i j h
  have hj : j < (chain (j+1)).n := lt_of_lt_of_le (Nat.lt_succ_self j) (cover_index _)
  rw [fixed (h.trans hj), fixed hj]
  exact (chain (j+1)).inc i j h hj

theorem x_bound (k : ℕ) : (chain k).x ≤ X*(7/8)^k := by
  induction k with
  | zero => simp [chain, start]
  | succ k ih =>
    rw [pow_succ]
    linarith [(next_stage k).smaller]

theorem x_zero : Tendsto (fun k => (chain k).x) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).const_mul X
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => (chain k).ready.xp.le) x_bound

theorem y_zero : Tendsto (fun k => (chain k).y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds x_zero
    (fun k => (chain k).ready.yp.le) (fun k => ?_)
  change (chain k).y ≤ (chain k).x
  linarith [(chain k).ready.tiny, (chain k).ready.xp]

private theorem prefix_sum (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (chain k).n, f (sequence i) =
    ∑ i ∈ range (chain k).n, f ((chain k).a i) :=
  sum_congr rfl fun _ hi => congrArg f (fixed (mem_range.mp hi))

private theorem sum_limit (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) {z : ℝ}
    (ht : Tendsto (fun k => ∑ i ∈ range (chain k).n, f i) atTop (𝓝 z)) :
    HasSum f z := by
  have hm : Monotone (fun n => ∑ i ∈ range n, f i) := fun _ _ hle =>
    sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun i _ _ => h i)
  exact (hasSum_iff_tendsto_nat_of_nonneg h z).mpr
    ((tendsto_iff_tendsto_subseq_of_monotone hm longer.tendsto_atTop).mpr ht)

theorem sum_x : HasSum (fun n => 1/(sequence n : ℝ)) X := by
  apply sum_limit _ (fun n => by positivity)
  have he : (fun k => ∑ i ∈ range (chain k).n, 1/(sequence i : ℝ)) =
      (fun k => X-(chain k).x) := by
    funext k
    rw [prefix_sum (fun m => 1/(m : ℝ)), (chain k).first]
  rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := X)).sub x_zero

theorem sum_shifted : HasSum (fun n => 1/((sequence n : ℝ)-1)) (X+Y) := by
  have hp (i : ℕ) : 0 ≤ 1/((sequence i : ℝ)-1) := by
    have hh : 2 ≤ (sequence i : ℝ) := by exact_mod_cast low i
    exact one_div_nonneg.mpr (by linarith)
  apply sum_limit _ hp
  have he : (fun k => ∑ i ∈ range (chain k).n, 1/((sequence i : ℝ)-1)) =
      (fun k => X+Y-((chain k).x+(chain k).y)) := by
    funext k
    rw [prefix_sum (fun m => 1/((m : ℝ)-1)), (chain k).second]
  rw [he]
  simpa only [add_zero, sub_zero] using
    (tendsto_const_nhds (x := X+Y)).sub (x_zero.add y_zero)

theorem large {b : ℝ} (hb : 1 ≤ b) (hu : b < 3/2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C*b^n < log (sequence n : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1/(3/2-b))
  obtain ⟨L, hL⟩ := exists_nat_gt C
  apply frequently_atTop.mpr
  intro n
  let k := K+L+n
  have hc : C < (k : ℝ)+1 := by
    have hl : (L : ℝ) ≤ k := by unfold k; exact_mod_cast (show L ≤ K+L+n by omega)
    linarith
  have hd : b ≤ base k := by
    have hk : (K : ℝ) ≤ k := by unfold k; exact_mod_cast (show K ≤ K+L+n by omega)
    have h : 1/((k : ℝ)+3) < 3/2-b := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by linarith : 0 < 3/2-b)).mp (hK.trans_le hk)]
    unfold base
    linarith
  obtain ⟨i, hi, hi', hs⟩ := (next_stage k).spike
  have hn := cover_index k
  have hnk : n ≤ k := Nat.le_add_left _ _
  refine ⟨i, hnk.trans (hn.trans hi), ?_⟩
  rw [fixed hi']
  have hb' : 0 < b := zero_lt_one.trans_le hb
  calc
    _ < ((k : ℝ)+1)*b^i := mul_lt_mul_of_pos_right hc (by positivity)
    _ ≤ ((k : ℝ)+1)*(base k)^i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb'.le hd i) (by positivity)
    _ ≤ _ := hs

/-- No sequence is supplied as an input. Both rational targets and the
simultaneous quantifiers over smaller bases are part of the conclusion. -/
theorem prescribed_spikes :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 2 ≤ a 0 ∧
      HasSum (fun n => 1/(a n : ℝ)) ((1/100 : ℚ) : ℝ) ∧
      HasSum (fun n => 1/((a n : ℝ)-1)) ((1/100 + 1/10^12 : ℚ) : ℝ) ∧
      ∀ b : ℝ, 1 ≤ b → b < 3/2 → ∀ C : ℝ,
        ∃ᶠ n : ℕ in atTop, C*b^n < log (a n : ℝ) := by
  refine ⟨sequence, increasing, low 0, ?_, ?_, fun _ hb hu => large hb hu⟩
  · simpa only [X, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using sum_x
  · simpa only [X, Y, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_pow] using sum_shifted

end Spikes
