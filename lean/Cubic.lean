import Estimates

/-!
The growth root and a nonnegative recurrence on a four-index window.
No monotonicity of the ratios of consecutive logarithms is assumed.
-/

noncomputable section
namespace Shifted

def cubic (x : ℝ) : ℝ := 2*x^3 - 3*x^2 - 1

private theorem cubic_inc {x y : ℝ} (hx : 1 < x) (hxy : x < y) : cubic x < cubic y := by
  have hp : 0 < (x-1)*(2*x-1) + (y-1)*(2*y-1) + 2*(x*y-1) := by
    have h₁ : 0 < x-1 := by linarith
    have h₂ : 0 < y-1 := by linarith
    have h₃ : 0 < 2*x-1 := by linarith
    have h₄ : 0 < 2*y-1 := by linarith
    have h₅ : 0 < x*y-1 := by nlinarith
    positivity
  apply sub_pos.mp
  rw [show cubic y - cubic x =
      (y-x)*((x-1)*(2*x-1) + (y-1)*(2*y-1) + 2*(x*y-1)) by unfold cubic; ring]
  exact mul_pos (sub_pos.mpr hxy) hp

theorem root_exists :
    ∃ b : ℝ, 1677/1000 ≤ b ∧ b ≤ 1678/1000 ∧ 2*b^3 = 3*b^2 + 1 := by
  have hc : Continuous cubic := by
    unfold cubic
    exact ((continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.mul (continuous_id.pow 2))).sub continuous_const
  have hm : (0 : ℝ) ∈ Set.Icc (cubic (1677/1000)) (cubic (1678/1000)) := by
    constructor <;> norm_num [cubic]
  obtain ⟨b, hb, h⟩ :=
    intermediate_value_Icc (by norm_num : (1677:ℝ)/1000 ≤ 1678/1000) hc.continuousOn hm
  refine ⟨b, hb.1, hb.2, ?_⟩
  unfold cubic at h
  linarith

theorem root_unique {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (ex : 2*x^3 = 3*x^2+1) (ey : 2*y^3 = 3*y^2+1) : x = y := by
  have hc : cubic x = cubic y := by unfold cubic; linarith
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((cubic_inc hx h).ne hc)
  · exact h
  · exact False.elim ((cubic_inc hy h).ne hc.symm)

private theorem comparison {b : ℝ} (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) :
    2*b^4 = b + 3*b^3 ∧ 4*b + 1 ≤ b^4 ∧ 24+3*b^3 ≤ 5*b^4 := by
  obtain ⟨w, hw, _, ew⟩ := root_exists
  have hlo : 1677/1000 ≤ b := by rw [root_unique hb (by linarith : 1 < w) he ew]; exact hw
  have h₄ : 2*b^4 = b + 3*b^3 := by linear_combination b * he
  refine ⟨h₄, ?_, ?_⟩ <;> nlinarith [sq_nonneg (b - 1677/1000)]

/-- Eliminate the negative coefficient by inspecting the preceding choice
of monomial. The two-step estimate is needed only in the last case. -/
theorem eliminate {w x y z h : ℝ}
    (a : z ≤ 4*w + 2*y - 3*x ∨ 2*z ≤ w + 3*y)
    (b : h ≤ 4*x + 2*z - 3*y ∨ 2*h ≤ x + 3*z) (c : h ≤ 3*y) :
    2*h ≤ x + 3*z ∨ h ≤ 4*x + w ∨ 5*h ≤ 24*w + 3*z := by
  rcases b with b|b
  · right
    rcases a with a|a
    · right
      linarith
    · left
      linarith
  · exact Or.inl b

def Frame (q : ℕ → ℝ) (M b : ℝ) (i : ℕ) : Prop :=
  ∀ j : ℕ, i ≤ j → j ≤ i+3 → q j ≤ M*b^j

variable {q : ℕ → ℝ} {M b : ℝ} {i : ℕ}

theorem advance (hb : 1 < b) (he : 2*b^3 = 3*b^2+1) (hM : 0 < M)
    (hf : Frame q M b i) (h₀ : Local q i) (h₁ : Local q (i+1))
    (h₂ : q (i+4) ≤ 3 * q (i+2)) :
    Frame q M b (i+1) := by
  have h₃ : q (i+3) ≤ M*b^i*b^3 := by
    rw [mul_assoc, ← pow_add]
    exact hf _ (by omega) le_rfl
  have hx : q (i+1) ≤ M*b^i*b := by
    rw [mul_assoc, ← pow_succ]
    exact hf _ (by omega) (by omega)
  have hw := hf i le_rfl (by omega)
  intro j hj hu
  by_cases hj' : j ≤ i+3
  · exact hf j (by omega) hj'
  have hj₄ : j = i+4 := by omega
  rw [hj₄, pow_add, ← mul_assoc]
  have hb' : 0 < b := by linarith
  have hc : 0 ≤ M*b^i := by positivity
  obtain ⟨ha, he', hd⟩ := comparison hb he
  rcases eliminate h₀.2 h₁.2 h₂ with e|e|e
  · linarith only [e, hx, h₃, congrArg (fun r => M*b^i*r) ha]
  · linarith only [e, hx, hw, mul_le_mul_of_nonneg_left he' hc]
  · linarith only [e, hw, h₃, mul_le_mul_of_nonneg_left hd hc]

end Shifted
