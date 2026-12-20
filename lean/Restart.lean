import Cubic
import Mathlib.Analysis.PSeries

/-!
After a large tail, all denominators for the next L steps have a
logarithm bounded by a fixed multiple of the current logarithm.
This allows the four-term induction to restart.
-/

noncomputable section
namespace Shifted
open Filter Real
open scoped Topology

variable {a : ℕ → ℕ} {b η K : ℝ} {i L : ℕ}

def weight (a : ℕ → ℕ) (η : ℝ) (i : ℕ) := (a i : ℝ) ^ (-η)

def bound (a : ℕ → ℕ) (η : ℝ) (L : ℕ) : ℝ := (∑' j, weight a η j) + L

theorem weight_pos (h : Admissible a) (η : ℝ) (n : ℕ) :
    0 < weight a η n := rpow_pos_of_pos (h.pos n) _

theorem bound_pos (h : Admissible a) (hs : Summable (weight a η)) (L : ℕ) :
    0 < bound a η L :=
  add_pos_of_pos_of_nonneg
    (hs.tsum_pos (fun j => (weight_pos h η j).le) 0 (weight_pos h η 0)) (Nat.cast_nonneg _)

theorem choose_length {η : ℝ} (hb : 1 < b) :
    ∃ L : ℕ, 4 ≤ L ∧ 81 * (1 + (L : ℝ)/(1-η)) ≤ b^(L-3) := by
  have hb' : 0 < b := by linarith
  have t₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hb
  have t₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have t : Tendsto (fun n : ℕ =>
      81*b^3 * (1 / b^n + ((n : ℝ) / b^n)/(1-η))) atTop (𝓝 0) := by
    simpa only [pow_zero, pow_one, zero_div, add_zero, mul_zero] using
      (t₀.add (t₁.div_const (1-η))).const_mul (81*b^3)
  obtain ⟨L, hL, he⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (t.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨L, hL, ?_⟩
  have hf : 81*b^3*(1+(L : ℝ)/(1-η)) / b^L < 1 := by
    convert he using 1
    ring
  have hh := (div_lt_iff₀ (by positivity : 0 < b^L)).mp hf
  apply le_of_mul_le_mul_left _ (by positivity : 0 < b^3)
  rw [← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ L)]
  linarith

namespace Admissible
variable (h : Admissible a)
include h

theorem tail_split_le (i L : ℕ) :
    R a i ≤ (L : ℝ) / (a i : ℝ) + R a (i+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hm : (a i : ℝ) ≤ (a (i+L) : ℝ) := by
      exact_mod_cast h.inc.monotone (by omega : i ≤ i+L)
    rw [h.r_step (i+L)] at ih
    rw [← Nat.add_assoc, Nat.cast_succ, add_div]
    linarith [one_div_le_one_div_of_le (h.pos i) hm]

theorem good_of_growth (hs : Summable (weight a η)) (ht : 0 < 1-η)
    (hg : log (a i : ℝ) ≤ (1-η) * log (a (i+L) : ℝ)) :
    Good a (bound a η L) i := by
  have ha := h.pos i
  have hf (j : ℕ) :
      (a i : ℝ) * term a (j+(i+L)) ≤ weight a η (j+(i+L)) := by
    let k := j+(i+L)
    have hk : (a (i+L) : ℝ) ≤ (a k : ℝ) := by
      exact_mod_cast h.inc.monotone (Nat.le_add_left _ _)
    have hm := hg.trans (mul_le_mul_of_nonneg_left (log_le_log (h.pos _) hk) ht.le)
    change (a i : ℝ) * (1 / (a k : ℝ)) ≤ (a k : ℝ)^(-η)
    rw [← div_eq_mul_one_div, rpow_def_of_pos (h.pos k), ← log_le_iff_le_exp
      (div_pos ha (h.pos k)), log_div ha.ne' (h.pos k).ne']
    linarith
  have hr := ((summable_nat_add_iff (i+L)).mpr h.sum₁).mul_left (a i : ℝ)
  have he := hr.tsum_le_tsum_of_inj (fun j : ℕ => j+(i+L))
    (fun _ _ h' => Nat.add_right_cancel h') (fun j _ => (weight_pos h η j).le) hf hs
  rw [tsum_mul_left] at he
  have hh : R a (i+L) ≤ (∑' j, weight a η j)/(a i : ℝ) := by
    rw [le_div_iff₀ ha, mul_comm]
    exact he
  unfold Good bound
  rw [add_div, add_comm]
  exact (h.tail_split_le i L).trans (add_le_add le_rfl hh)

theorem prefix_split_le (K : ℝ) (i m n : ℕ) (hm : m ≤ n) :
    Q a K (i+m) ≤ Q a K i + (m : ℝ) * log (a (i+n) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (a (i+m) : ℝ) ≤ (a (i+n) : ℝ) := by
      exact_mod_cast h.inc.monotone (by omega : i+m ≤ i+n)
    rw [← Nat.add_assoc, Q_step, Nat.cast_succ]
    linarith [ih (by omega), log_le_log (h.pos _) he]

theorem bad_bound (hs : Summable (weight a η)) (ht : 0 < 1-η) (hK : 0 < K)
    (bad : ¬Good a (bound a η L) i) :
    Q a K (i+L) ≤ (1+(L : ℝ)/(1-η)) * Q a K (i+1) := by
  have hf : (1-η) * log (a (i+L) : ℝ) < log (a i : ℝ) :=
    lt_of_not_ge (fun hg => bad (h.good_of_growth hs ht hg))
  have hi : log (a (i+L) : ℝ) ≤ Q a K (i+1)/(1-η) := by
    rw [le_div_iff₀ ht, Q_step]
    linarith [Q_pos a hK i]
  calc
    _ ≤ _ := h.prefix_split_le K i L L le_rfl
    _ ≤ Q a K (i+1) + (L : ℝ) * (Q a K (i+1)/(1-η)) :=
      add_le_add (Q_mono _ _ (by omega : i ≤ i+1)) (mul_le_mul_of_nonneg_left hi
        (Nat.cast_nonneg _))
    _ = _ := by ring

end Admissible


theorem iter_crude {q : ℕ → ℝ} (hc : ∀ i, q (i+1) ≤ 3*q i) (i L : ℕ) :
    q (i+L) ≤ (3:ℝ)^L * q i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, pow_succ]
    linarith [hc (i+L)]

theorem move_frame (h : Admissible a) (hs : Summable (weight a η)) (ht : 0 < 1-η)
    (hb : 1 < b) (he : 2*b^3 = 3*b^2+1)
    (hL : 4 ≤ L) (hl : 81 * (1+(L : ℝ)/(1-η)) ≤ b^(L-3))
    (hK : 0 < K) (hc : ∀ i, Q a K (i+1) ≤ 3 * Q a K i)
    (hoff : ∀ i, Good a (bound a η L) i → Good a (bound a η L) (i+1) →
      Q a K (i+2) ≤ 3 * Q a K i)
    (hlocal : ∀ i, Good a (bound a η L) i → Good a (bound a η L) (i+1) →
      Good a (bound a η L) (i+2) → Local (Q a K) i)
    {M : ℝ} (hM : 0 < M) (hf : Frame (Q a K) M b i) :
    ∃ k, i < k ∧ k ≤ i+L ∧ Frame (Q a K) M b k := by
  by_cases hg : ∀ j, i ≤ j → j ≤ i+3 → Good a (bound a η L) j
  · have g₀ := hg i le_rfl (by omega)
    have g₁ := hg (i+1) (by omega) (by omega)
    have g₂ := hg (i+2) (by omega) (by omega)
    have g₃ := hg (i+3) (by omega) le_rfl
    exact ⟨i+1, by omega, by omega, advance hb he hM hf (hlocal _ g₀ g₁ g₂)
      (hlocal _ g₁ g₂ g₃) (hoff _ g₂ g₃)⟩
  push Not at hg
  obtain ⟨j, hj, hj', bad⟩ := hg
  refine ⟨j+(L-3), by omega, by omega, fun m hm hm' => ?_⟩
  have hb' : 0 < b := by linarith
  have hh : Q a K (j+1) ≤ 81 * Q a K i := by
    refine (Q_mono a K (by omega : j+1 ≤ i+4)).trans ?_
    have hh' := iter_crude hc i 4
    norm_num at hh'
    exact hh'
  have hq := Q_pos a hK i
  have hu := hf i le_rfl (by omega)
  calc
    _ ≤ Q a K (j+L) := Q_mono _ _ (by omega)
    _ ≤ _ := h.bad_bound hs ht hK bad
    _ ≤ (1+(L : ℝ)/(1-η)) * (81*Q a K i) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 81*(1+(L : ℝ)/(1-η)) * Q a K i := by ring
    _ ≤ b^(L-3)*(M*b^i) := mul_le_mul hl hu hq.le (by positivity)
    _ = M*b^(i+(L-3)) := by rw [pow_add]; ring
    _ ≤ M*b^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hb.le (by omega)) hM.le

theorem cover {q : ℕ → ℝ} {M : ℝ} (hb : 1 < b) (hM : 0 < M)
    (hm : Monotone q) (hc : ∀ i, q (i+1) ≤ 3*q i)
    (h₀ : Frame q M b 0)
    (hs : ∀ i, Frame q M b i → ∃ k, i < k ∧ k ≤ i+L ∧ Frame q M b k)
    (n : ℕ) : q n ≤ 3^L * M * b^n := by
  have aux (t : ℕ) : ∃ i, i ≤ t ∧ t ≤ i+L ∧ Frame q M b i := by
    induction t with
    | zero => exact ⟨0, le_rfl, by omega, h₀⟩
    | succ t ih =>
      obtain ⟨i, hi, hi', hf⟩ := ih
      by_cases h : t+1 ≤ i+L
      · exact ⟨i, by omega, h, hf⟩
      obtain ⟨k, hk, hk', hf'⟩ := hs i hf
      exact ⟨k, by omega, by omega, hf'⟩
  obtain ⟨k, hk, hk', hf⟩ := aux n
  calc
    q n ≤ q (k+L) := hm hk'
    _ ≤ _ := iter_crude hc k L
    _ ≤ 3^L * (M*b^n) := mul_le_mul_of_nonneg_left ((hf k le_rfl (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hk) hM.le)) (by positivity)
    _ = _ := by ring

/-- The ceiling with a power summability hypothesis. -/
theorem ceiling (h : Admissible a) (hs : Summable (weight a η)) (hη : η < 1)
    (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, log (a n : ℝ) ≤ C*b^n := by
  obtain ⟨L, hL, hl⟩ := choose_length (η := η) hb
  obtain ⟨K, hK, hc, hoff, hlocal⟩ := h.controls (bound_pos h hs L)
  let M := Q a K 3
  have hM : 0 < M := Q_pos a hK 3
  have hb' : 0 < b := by linarith
  have h₀ : Frame (Q a K) M b 0 := by
    intro j _ hj
    exact (Q_mono a K hj).trans (le_mul_of_one_le_right hM.le (one_le_pow₀ hb.le))
  have hstep := fun (i : ℕ) (hf : Frame (Q a K) M b i) =>
    move_frame h hs (sub_pos.mpr hη) hb he hL hl hK hc hoff hlocal hM hf
  refine ⟨3^L * M * b, by positivity, fun n => ?_⟩
  have hu := cover hb hM (Q_mono a K) hc h₀ hstep (n+1)
  rw [Q_step, pow_succ] at hu
  linarith [Q_pos a hK n]

end Shifted
