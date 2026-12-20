import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Rational shifted reciprocal sums, positive tails, and integer clearing factors.
All series use indices starting at zero. The tail at n includes the term at n.
-/

noncomputable section
namespace Shifted
open Real Finset

def term (a : ℕ → ℕ) (i : ℕ) : ℝ := 1 / (a i : ℝ)
def shifted (a : ℕ → ℕ) (i : ℕ) : ℝ := 1 / ((a i : ℝ) - 1)
def tail (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j, f (j+n)
def R (a : ℕ → ℕ) (n : ℕ) := tail (term a) n
def S (a : ℕ → ℕ) (n : ℕ) := tail (shifted a) n
def P (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, log (a i : ℝ)

structure Admissible (a : ℕ → ℕ) : Prop where
  inc : StrictMono a
  lo : ∀ i, 2 ≤ a i
  first : ∃ q : ℚ, HasSum (term a) (q : ℝ)
  second : ∃ q : ℚ, HasSum (shifted a) (q : ℝ)

theorem tail_split {f : ℕ → ℝ} (hf : Summable f) (n : ℕ) :
    tail f n = f n + tail f (n+1) := by
  unfold tail
  simpa only [zero_add, Nat.add_assoc, Nat.add_comm 1 n] using
    ((summable_nat_add_iff n).mpr hf).tsum_eq_zero_add

variable {a : ℕ → ℕ}

theorem P_step (a : ℕ → ℕ) (n : ℕ) :
    P a (n+1) = P a n + log (a n : ℝ) := sum_range_succ _ _

theorem P_nn (a : ℕ → ℕ) (n : ℕ) : 0 ≤ P a n :=
  sum_nonneg fun _ _ => log_natCast_nonneg _

namespace Admissible
variable (h : Admissible a)
include h

theorem two (n : ℕ) : 2 ≤ (a n : ℝ) := by exact_mod_cast h.lo n
theorem pos (n : ℕ) : 0 < (a n : ℝ) := by linarith [h.two n]
theorem sub_pos (n : ℕ) : 0 < (a n : ℝ) - 1 := by linarith [h.two n]
theorem term_pos (n : ℕ) : 0 < term a n := one_div_pos.mpr (h.pos n)
theorem shifted_pos (n : ℕ) : 0 < shifted a n := one_div_pos.mpr (h.sub_pos n)
theorem sum₁ : Summable (term a) := h.first.choose_spec.summable
theorem sum₂ : Summable (shifted a) := h.second.choose_spec.summable

theorem r_step (n : ℕ) : R a n = 1 / (a n : ℝ) + R a (n+1) :=
  tail_split h.sum₁ n

theorem s_step (n : ℕ) : S a n = 1 / ((a n : ℝ) - 1) + S a (n+1) :=
  tail_split h.sum₂ n

theorem r_head (n : ℕ) : 1 / (a n : ℝ) ≤ R a n := by
  simpa only [zero_add, R, term, tail] using
    ((summable_nat_add_iff n).mpr h.sum₁).le_tsum 0
      (fun j _ => (h.term_pos (j+n)).le)

theorem r_pos (n : ℕ) : 0 < R a n := (h.term_pos n).trans_le (h.r_head n)

theorem r_le (n : ℕ) : R a n ≤ R a 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [h.r_step n] at ih
    linarith [show 0 < 1 / (a n : ℝ) from h.term_pos n]

theorem gap_pos (n : ℕ) : 0 < S a n - R a n := by
  have hr := (summable_nat_add_iff n).mpr h.sum₁
  have hs := (summable_nat_add_iff n).mpr h.sum₂
  have hp (j : ℕ) : 0 < shifted a (j+n) - term a (j+n) :=
    _root_.sub_pos.mpr (one_div_lt_one_div_of_lt (h.sub_pos _) (sub_lt_self _ one_pos))
  unfold S R tail
  rw [← hs.tsum_sub hr]
  exact (hs.sub hr).tsum_pos (fun j => (hp j).le) 0 (hp 0)

theorem s_pos (n : ℕ) : 0 < S a n := by linarith [h.r_pos n, h.gap_pos n]

theorem s_le (n : ℕ) : S a n ≤ 2 * R a n := by
  unfold S R tail
  have hr := (summable_nat_add_iff n).mpr h.sum₁
  have hs := (summable_nat_add_iff n).mpr h.sum₂
  rw [← hr.tsum_mul_left]
  refine hs.tsum_le_tsum (fun j => ?_) (hr.mul_left 2)
  unfold shifted term
  have ha := h.pos (j+n)
  have hb := h.sub_pos (j+n)
  field_simp
  linarith [h.two (j+n)]

theorem gap_le (n : ℕ) : S a n - R a n ≤ (1 / (a n : ℝ)) * S a n := by
  have hr := (summable_nat_add_iff n).mpr h.sum₁
  have hs := (summable_nat_add_iff n).mpr h.sum₂
  unfold S R tail
  rw [← hs.tsum_sub hr, ← hs.tsum_mul_left]
  refine (hs.sub hr).tsum_le_tsum (fun j => ?_) (hs.mul_left _)
  have hm : (a n : ℝ) ≤ (a (j+n) : ℝ) := by
    exact_mod_cast h.inc.monotone (Nat.le_add_left n j)
  calc
    _ = (1 / (a (j+n) : ℝ)) * shifted a (j+n) := by
      unfold shifted term
      have ha := h.pos (j+n)
      have hb := h.sub_pos (j+n)
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (h.pos n) hm)
      (h.shifted_pos _).le

theorem gap_prod (n : ℕ) : S a n - R a n ≤ R a n * S a n :=
  (h.gap_le n).trans (mul_le_mul_of_nonneg_right (h.r_head n) (h.s_pos n).le)

end Admissible


/-- The asserted value is the image of an integer in the reals. -/
def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

namespace Whole
variable {x y : ℝ}

theorem ofNat (i : ℕ) : Whole (i : ℝ) := ⟨i, by simp⟩
theorem one : Whole 1 := ⟨1, by simp⟩
theorem add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m+n, by simp⟩
theorem sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m-n, by simp⟩
theorem mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m*n, by simp⟩
theorem ge_one (hx : Whole x) (hp : 0 < x) : 1 ≤ x := by
  obtain ⟨z, rfl⟩ := hx
  have hz : (0 : ℤ) < z := by exact_mod_cast hp
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)
end Whole

structure Clears (r s X Y : ℝ) : Prop where
  xp : 0 < X
  yp : 0 < Y
  xi : Whole X
  yi : Whole Y
  ri : Whole (X*r)
  si : Whole (Y*s)

private theorem clear_one (a : ℕ → ℕ) {f t : ℕ → ℝ}
    (ht : ∀ i, t i = 1 / f i) (hp : ∀ i, 0 < f i)
    (hi : ∀ i, Whole (f i)) (hu : ∀ i, f i ≤ (a i : ℝ))
    {q : ℚ} (hq : HasSum t (q : ℝ)) (n : ℕ) :
    ∃ X : ℝ, 0 < X ∧ Whole X ∧ Whole (X * tail t n) ∧
      X ≤ (q.den : ℝ) * exp (P a n) := by
  induction n with
  | zero =>
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    refine ⟨q.den, hd, Whole.ofNat _, ⟨q.num, ?_⟩, ?_⟩
    · have h0 : tail t 0 = (q : ℝ) := by simpa [tail] using hq.tsum_eq
      rw [h0, Rat.cast_def]
      field_simp
    · simp [P]
  | succ n ih =>
    obtain ⟨X, hx, hiX, hiT, huX⟩ := ih
    refine ⟨X * f n, mul_pos hx (hp n), hiX.mul (hi n), ?_, ?_⟩
    · have hmul : X*f n*tail t (n+1) = f n * (X*tail t n) - X := by
        rw [tail_split hq.summable n, ht]
        have hf := hp n
        field_simp
        ring
      rw [hmul]
      exact ((hi n).mul hiT).sub hiX
    · rw [P_step, exp_add, exp_log ((hp n).trans_le (hu n)), ← mul_assoc]
      exact mul_le_mul huX (hu n) (hp n).le (hx.le.trans huX)

theorem Admissible.clears (h : Admissible a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ X Y : ℝ, Clears (R a n) (S a n) X Y ∧
      X * Y ≤ C * exp (2 * P a n) := by
  obtain ⟨q, hq⟩ := h.first
  obtain ⟨p, hp⟩ := h.second
  have hq0 : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hp0 : 0 < (p.den : ℝ) := by exact_mod_cast p.den_pos
  refine ⟨(q.den : ℝ) * p.den, mul_pos hq0 hp0, fun n => ?_⟩
  obtain ⟨X, hx, ix, ir, ux⟩ := clear_one a (f := fun i => (a i : ℝ))
    (fun _ => rfl) h.pos (fun i => Whole.ofNat (a i)) (fun _ => le_rfl) hq n
  obtain ⟨Y, hy, iy, is', uy⟩ := clear_one a (f := fun i => (a i : ℝ) - 1)
    (fun _ => rfl) h.sub_pos (fun i => (Whole.ofNat (a i)).sub Whole.one)
    (fun _ => sub_le_self _ one_pos.le) hp n
  refine ⟨X, Y, ⟨hx, hy, ix, iy, ir, is'⟩, ?_⟩
  calc
    _ ≤ _ := mul_le_mul ux uy hy.le (hx.le.trans ux)
    _ = _ := by rw [two_mul, exp_add]; ring

end Shifted
