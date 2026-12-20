import Tails

/-!
Two integer residuals. The second uses both consecutive denominators.
The variables u and v in its expansion start after both terms.
-/

noncomputable section
namespace Shifted

def off (r s : ℝ) : ℝ := r - s + r*s

def pair (a b r s : ℝ) : ℝ :=
  4 - (2*a*b+a+b-2)*r + (2*a*b-3*a-3*b+2)*s + (2*a*b-a-b+1)*r*s

namespace Clears

variable {X Y r s : ℝ} (h : Clears r s X Y)
include h

theorem gap_int : Whole (X*Y*(s-r)) := by
  rw [show X*Y*(s-r) = X*(Y*s)-Y*(X*r) by ring]
  exact (h.xi.mul h.si).sub (h.yi.mul h.ri)

theorem off_int : Whole (X*Y*off r s) := by
  rw [show X*Y*off r s = X*r*(Y*s)-X*Y*(s-r) by unfold off; ring]
  exact (h.ri.mul h.si).sub h.gap_int

theorem pair_int (a b : ℕ) : Whole (X*Y*pair a b r s) := by
  obtain ⟨x, hx⟩ := h.xi
  obtain ⟨y, hy⟩ := h.yi
  obtain ⟨u, hu⟩ := h.ri
  obtain ⟨v, hv⟩ := h.si
  let m := (a : ℤ)
  let n := (b : ℤ)
  refine ⟨4*x*y-(2*m*n+m+n-2)*u*y+(2*m*n-3*m-3*n+2)*v*x+
    (2*m*n-m-n+1)*u*v, ?_⟩
  unfold pair m n
  push_cast
  rw [← hu, ← hv, ← hx, ← hy]
  ring

end Clears

private def L (a b : ℝ) :=
  (a+b-1)*(1/(a*(a-1)) + 1/(b*(b-1)))
private def M (a b : ℝ) :=
  (a-1)*(b-1)*(2+1/a+1/b)
private def N (a b : ℝ) := 2*a*b-a-b+1

variable {a b u v : ℝ}

set_option maxHeartbeats 600000 in
private theorem expansion (ha : 2 ≤ a) (hb : a ≤ b) (u v : ℝ) :
    pair a b (1/a + 1/b + u) (1/(a-1)+1/(b-1)+v) =
      L a b * u + M a b * (v-u) + N a b * u*v := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a-1 := by linarith
  have hb1 : 0 < b-1 := by linarith
  unfold pair L M N
  field_simp
  ring

private theorem left_bounds (ha : 2 ≤ a) (hb : a ≤ b) :
    0 < L a b ∧ L a b ≤ 8*b/a^2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a-1 := by linarith
  have hb1 : 0 < b-1 := by linarith
  have hp : 0 < a+b-1 := by linarith
  have hx : 1/(a*(a-1)) ≤ 2/a^2 := by
    field_simp
    linarith
  have hy : 1/(b*(b-1)) ≤ 1/(a*(a-1)) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold L
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (2*b)*(2/a^2+2/a^2) := mul_le_mul (by linarith)
      (add_le_add hx (hy.trans hx)) (by positivity) (by positivity)
    _ = _ := by ring

private theorem mid_bounds (ha : 2 ≤ a) (hb : a ≤ b) :
    0 < M a b ∧ M a b ≤ 4*a*b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a-1 := by linarith
  have hb1 : 0 < b-1 := by linarith
  have hx : 1/a ≤ 1 := (div_le_iff₀ ha0).mpr (by linarith)
  have hy : 1/b ≤ 1 := (div_le_iff₀ hb0).mpr (by linarith)
  unfold M
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ a*b*4 := by gcongr <;> linarith
    _ = _ := by ring

private theorem right_bounds (ha : 2 ≤ a) (hb : a ≤ b) :
    0 < N a b ∧ N a b ≤ 2*a*b := by
  unfold N
  constructor
  · nlinarith
  · linarith

theorem pair_bounds (ha : 2 ≤ a) (hb : a ≤ b) (hu : 0 < u)
    (hv : 0 < v-u) (hs : v ≤ 2*u) (hd : v-u ≤ u*v) :
    0 < pair a b (1/a + 1/b + u) (1/(a-1)+1/(b-1)+v) ∧
    pair a b (1/a + 1/b + u) (1/(a-1)+1/(b-1)+v) ≤
      8*b/a^2*u + 12*a*b*u^2 := by
  obtain ⟨hl, hl'⟩ := left_bounds ha hb
  obtain ⟨hm, hm'⟩ := mid_bounds ha hb
  obtain ⟨hn, hn'⟩ := right_bounds ha hb
  have hv0 : 0 < v := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [expansion ha hb]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 8*b/a^2*u + 4*a*b*(u*(2*u)) + 2*a*b*u*(2*u) := by
      have hh := hd.trans (mul_le_mul_of_nonneg_left hs hu.le)
      gcongr
    _ = _ := by ring


private theorem off_split (ha : 2 ≤ a) (u v : ℝ) :
    off (1/a + u) (1/(a-1) + v) = 1/a*v + 1/(a-1)*u + (u*v - (v-u)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a-1 := by linarith
  unfold off
  field_simp
  ring

namespace Admissible
variable {d : ℕ → ℕ} (h : Admissible d)
include h

theorem off_pos (i : ℕ) : 0 < off (R d i) (S d i) := by
  rw [h.r_step i, h.s_step i, off_split (h.two i)]
  have h₁ := h.term_pos i
  have h₂ := h.shifted_pos i
  unfold term at h₁
  unfold shifted at h₂
  exact add_pos_of_pos_of_nonneg
    (add_pos (mul_pos h₁ (h.s_pos _)) (mul_pos h₂ (h.r_pos _)))
    (sub_nonneg.mpr (h.gap_prod _))

theorem off_le (i : ℕ) : off (R d i) (S d i) ≤ 4 * R d i * R d (i+1) := by
  rw [h.r_step i, h.s_step i, off_split (h.two i)]
  have hu := h.r_pos (i+1)
  have he := h.s_le (i+1)
  have ha := h.pos i
  have hb := h.sub_pos i
  have hx : 1/((d i : ℝ)-1) ≤ 2*(1/(d i : ℝ)) := by
    field_simp
    linarith [h.two i]
  have h₁ := mul_le_mul_of_nonneg_left he (one_div_pos.mpr ha).le
  have h₂ := mul_le_mul_of_nonneg_left he hu.le
  have h₃ := mul_le_mul_of_nonneg_right hx hu.le
  linarith [h.gap_pos (i+1), sq_nonneg (R d (i+1))]

theorem pair_estimate (i : ℕ) :
    0 < pair (d i) (d (i+1)) (R d i) (S d i) ∧
    pair (d i) (d (i+1)) (R d i) (S d i) ≤
      8*(d (i+1) : ℝ)/(d i : ℝ)^2*R d (i+2) +
      12*(d i : ℝ)*(d (i+1) : ℝ)*R d (i+2)^2 := by
  have hb : (d i : ℝ) ≤ (d (i+1) : ℝ) := by exact_mod_cast h.inc.monotone (Nat.le_succ i)
  have hr : R d i = 1/(d i : ℝ) + 1/(d (i+1) : ℝ) + R d (i+2) := by
    rw [h.r_step i, h.r_step (i+1)]
    exact (add_assoc _ _ _).symm
  have hs : S d i = 1/((d i : ℝ)-1) + 1/((d (i+1) : ℝ)-1) + S d (i+2) := by
    rw [h.s_step i, h.s_step (i+1)]
    exact (add_assoc _ _ _).symm
  rw [hr, hs]
  exact pair_bounds (h.two i) hb (h.r_pos _) (h.gap_pos _) (h.s_le _) (h.gap_prod _)

end Admissible

end Shifted
