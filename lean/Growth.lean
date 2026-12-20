import Restart

/-!
Main statements. The input sequence starts at n = 0. Both reciprocal
sums converge in the reals to rational values. The logarithm is natural.
-/

noncomputable section
namespace Shifted
open Real Filter
open scoped Topology

variable {a : ℕ → ℕ} {b : ℝ}

theorem power_sum_of_polynomial {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (hu : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≤ (a n : ℝ)) :
    ∃ η : ℝ, η < 1 ∧ Summable (weight a η) := by
  let η := (p+1)/(2*p)
  have hd : 0 < 2*p := by linarith
  have hη : η < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hn : 0 < η := div_pos (by linarith) hd
  have he : p * (-η) < -1 := by
    have hh := (div_eq_iff hd.ne').mp (show (p+1)/(2*p) = η from rfl)
    linarith
  have hs := (summable_nat_rpow.mpr he).mul_left (c^(-η))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and (eventually_gt_atTop 0))
  refine ⟨η, hη, (summable_nat_add_iff N).mp ?_⟩
  apply Summable.of_nonneg_of_le (fun _ => rpow_nonneg (Nat.cast_nonneg _) _)
    _ ((summable_nat_add_iff N).mpr hs)
  intro k
  obtain ⟨hk, hpos⟩ := hN (k+N) (Nat.le_add_left _ _)
  have hm : 0 < ((k+N : ℕ) : ℝ) := by exact_mod_cast hpos
  have h' := rpow_le_rpow_of_nonpos (mul_pos hc (rpow_pos_of_pos hm p)) hk (neg_nonpos.mpr hn.le)
  rw [mul_rpow hc.le (rpow_nonneg hm.le _), ← rpow_mul hm.le] at h'
  exact h'

/-- Endpoint estimate for any polynomial lower bound of degree greater
than one. The constant can depend on the input sequence. -/
theorem polynomial_ceiling (h : Admissible a) (hb : 1 < b) (he : 2*b^3 = 3*b^2+1)
    {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (hu : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≤ (a n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, log (a n : ℝ) ≤ C*b^n := by
  obtain ⟨η, hη, hs⟩ := power_sum_of_polynomial hc hp hu
  exact ceiling h hs hη hb he

/-- Without any extra growth condition there is an infinite subsequence
with the same upper bound. -/
theorem frequently_ceiling (h : Admissible a) (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ n : ℕ in atTop, log (a n : ℝ) ≤ C*b^n := by
  by_cases hu : ∀ᶠ n : ℕ in atTop, b^n ≤ log (a n : ℝ)
  · have hb' : 0 < b := by linarith
    have hf := (tendsto_pow_const_div_const_pow_of_one_lt 2 hb).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    have hg : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ)^(2:ℝ) ≤ (a n : ℝ) := by
      filter_upwards [hu, hf] with n hn hn'
      have h₀ := (div_lt_iff₀ (by positivity : 0 < b^n)).mp hn'
      have h₁ := log_le_sub_one_of_pos (h.pos n)
      rw [one_mul, rpow_two]
      linarith
    obtain ⟨C, hC, hc⟩ := polynomial_ceiling h hb he (by norm_num) (by norm_num) hg
    exact ⟨C, hC, (Eventually.of_forall hc).frequently⟩
  · exact ⟨1, one_pos, (not_eventually.mp hu).mono (fun n hn => by
      rw [one_mul]
      exact (lt_of_not_ge hn).le)⟩

theorem no_divergence (h : Admissible a) (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) :
    ¬ Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ)/b^n)) atTop atTop := by
  obtain ⟨C, _, hc⟩ := frequently_ceiling h hb he
  intro hd
  obtain ⟨n, hn, hn'⟩ := (hc.and_eventually (hd.eventually
    (eventually_gt_atTop (exp C)))).exists
  have hb' : 0 < b := by linarith
  change exp C < (a n : ℝ) ^ ((1 : ℝ)/b^n) at hn'
  rw [rpow_def_of_pos (h.pos n), exp_lt_exp, ← div_eq_mul_one_div,
    lt_div_iff₀ (by positivity : 0 < b^n)] at hn'
  exact hn.not_gt hn'

/-- The universal upper bound on the lower exponential rate of the logs. -/
theorem larger_bases (h : Admissible a) (hb : 1 < b) (he : 2*b^3 = 3*b^2+1)
    {d : ℝ} (hd : b < d) :
    ∃ᶠ n : ℕ in atTop, log (a n : ℝ) < d^n := by
  have hb' : 0 < b := by linarith
  have hdb : 1 < d/b := (lt_div_iff₀ hb').mpr (by linarith)
  obtain ⟨C, _, hc⟩ := frequently_ceiling h hb he
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hdb).eventually (eventually_gt_atTop C)
  refine (hc.and_eventually hg).mono (fun n hh => hh.1.trans_lt ?_)
  have hf : C < (d/b)^n := hh.2
  rw [div_pow, lt_div_iff₀ (by positivity : 0 < b^n)] at hf
  exact hf

/-- Self-contained form of the principal theorem. -/
theorem shifted_denominator_ceiling
    (a : ℕ → ℕ) (ha : StrictMono a) (ha₂ : 2 ≤ a 0)
    (h₁ : ∃ q : ℚ, HasSum (fun n : ℕ => 1 / (a n : ℝ)) (q : ℝ))
    (h₂ : ∃ s : ℚ, HasSum (fun n : ℕ => 1 / ((a n : ℝ)-1)) (s : ℝ))
    (b : ℝ) (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) :
    (¬ Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ)/b^n)) atTop atTop) ∧
    (∀ d : ℝ, b < d → ∃ᶠ n : ℕ in atTop, log (a n : ℝ) < d^n) ∧
    (∀ c p : ℝ, 0 < c → 1 < p → (∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≤ (a n : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, log (a n : ℝ) ≤ C*b^n) := by
  have h : Admissible a := ⟨ha, fun i => ha₂.trans (ha.monotone (Nat.zero_le i)), h₁, h₂⟩
  exact ⟨no_divergence h hb he, fun _ => larger_bases h hb he,
    fun _ _ => polynomial_ceiling h hb he⟩

end Shifted
