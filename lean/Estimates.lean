import Residuals

/-!
The logarithmic recurrence. A common additive shift of all prefix sums absorbs
the cost of clearing denominators and of the chosen local tail bound.
-/

noncomputable section
namespace Shifted
open Real

def Good (a : ℕ → ℕ) (T : ℝ) (i : ℕ) : Prop := R a i ≤ T / (a i : ℝ)

def Q (a : ℕ → ℕ) (K : ℝ) (i : ℕ) := P a i + K

/-- Two steps are controlled by the off-diagonal integer. At three steps,
one of the two monomials in the bound for the new integer must dominate. -/
def Local (q : ℕ → ℝ) (i : ℕ) : Prop :=
  q (i+2) ≤ 3*q i ∧
  (q (i+3) ≤ 4*q i + 2*q (i+2) - 3*q (i+1) ∨
    2*q (i+3) ≤ q i + 3*q (i+2))

variable {a : ℕ → ℕ} {i : ℕ} {X Y C T K : ℝ}

theorem Q_step (a : ℕ → ℕ) (K : ℝ) (i : ℕ) :
    Q a K (i+1) = Q a K i + log (a i : ℝ) := by
  unfold Q
  rw [P_step]
  ring

theorem Q_pos (a : ℕ → ℕ) (hK : 0 < K) (i : ℕ) : 0 < Q a K i :=
  add_pos_of_nonneg_of_pos (P_nn _ _) hK

theorem Q_mono (a : ℕ → ℕ) (K : ℝ) : Monotone (Q a K) := by
  refine monotone_nat_of_le_succ (fun i => ?_)
  rw [Q_step]
  exact le_add_of_nonneg_right (log_natCast_nonneg _)

private theorem cost {r s Z W p : ℝ} (h : Clears r s X Y)
    (hc : 0 < C) (hxy : X*Y ≤ C*exp (2*p)) (hi : Whole (X*Y*Z))
    (hz : 0 < Z) (hw : Z ≤ W) :
    0 ≤ log C + 2*p + log W := by
  have he := hi.ge_one (mul_pos (mul_pos h.xp h.yp) hz)
  have he' : 1 ≤ C * exp (2*p) * W :=
    he.trans (mul_le_mul hxy hw hz.le (by positivity))
  have u := log_nonneg he'
  rw [log_mul (by positivity) (hz.trans_le hw).ne', log_mul hc.ne'
      (exp_pos _).ne', log_exp] at u
  exact u

private theorem crude (h : Admissible a) (hc : 0 < C)
    (hcl : Clears (R a i) (S a i) X Y) (hxy : X*Y ≤ C*exp (2*P a i))
    (hK : log C + log (2*R a 0) ≤ 2*K) :
    Q a K (i+1) ≤ 3*Q a K i := by
  have ha := h.pos i
  have hr := h.r_pos 0
  have hg : S a i - R a i ≤ 2*R a 0 / (a i : ℝ) := by
    refine (h.gap_le i).trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right ((h.s_le i).trans
      (mul_le_mul_of_nonneg_left (h.r_le i) (by norm_num))) ha.le
  have e := cost hcl hc hxy hcl.gap_int (h.gap_pos i) hg
  rw [log_div (by positivity) ha.ne'] at e
  unfold Q
  rw [P_step]
  linarith

private theorem two_step (h : Admissible a) (hc : 0 < C) (ht : 0 < T)
    (hcl : Clears (R a i) (S a i) X Y) (hxy : X*Y ≤ C*exp (2*P a i))
    (g₀ : Good a T i) (g₁ : Good a T (i+1))
    (hK : log C + log (4*T^2) ≤ 2*K) :
    Q a K (i+2) ≤ 3*Q a K i := by
  have ha := h.pos i
  have hb := h.pos (i+1)
  have he : off (R a i) (S a i) ≤ 4*T^2 / (a i : ℝ) / (a (i+1) : ℝ) := by
    refine (h.off_le i).trans ?_
    calc
      _ ≤ 4*(T/(a i : ℝ))*(T/(a (i+1) : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left g₀ (by norm_num)) g₁
          (h.r_pos _).le (by positivity)
      _ = _ := by ring
  have e := cost hcl hc hxy hcl.off_int (h.off_pos i) he
  rw [log_div (by positivity) hb.ne', log_div (by positivity) ha.ne'] at e
  unfold Q
  rw [P_step a (i+1), P_step a i]
  linarith

private theorem either_term {x y z : ℝ} (h : z ≤ x+y) : z ≤ 2*x ∨ z ≤ 2*y := by
  rcases le_total x y with hxy|hyx
  · right
    linarith
  · left
    linarith

private theorem three_step (h : Admissible a) (hc : 0 < C) (ht : 0 < T)
    (hcl : Clears (R a i) (S a i) X Y) (hxy : X*Y ≤ C*exp (2*P a i))
    (g₂ : Good a T (i+2))
    (hK₁ : log C + log (16*T) ≤ 2*K)
    (hK₂ : log C + log (24*T^2) ≤ 2*K) :
    Q a K (i+3) ≤ 4*Q a K i + 2*Q a K (i+2) - 3*Q a K (i+1) ∨
      2*Q a K (i+3) ≤ Q a K i + 3*Q a K (i+2) := by
  have ha := h.pos i
  have hb := h.pos (i+1)
  have hd := h.pos (i+2)
  have hr := h.r_pos (i+2)
  have w := hcl.pair_int (a i) (a (i+1))
  obtain ⟨hp, he⟩ := h.pair_estimate i
  unfold Good at g₂
  rcases either_term he with h₁|h₂
  · left
    have hu : 2 * (8*(a (i+1) : ℝ)/(a i : ℝ)^2*R a (i+2)) ≤
        16*T * (a (i+1) : ℝ) / (a i : ℝ)^2 / (a (i+2) : ℝ) := by
      calc
        _ ≤ 2 * (8*(a (i+1) : ℝ)/(a i : ℝ)^2*(T/(a (i+2) : ℝ))) := by gcongr
        _ = _ := by ring
    have e := cost hcl hc hxy w hp (h₁.trans hu)
    rw [log_div (by positivity) hd.ne', log_div (by positivity) (by positivity),
        log_mul (by positivity) hb.ne', log_pow] at e
    norm_num at e
    unfold Q
    rw [P_step a (i+2), P_step a (i+1), P_step a i]
    linarith
  · right
    have hu : 2 * (12*(a i : ℝ)*(a (i+1) : ℝ)*R a (i+2)^2) ≤
        24*T^2 * (a i : ℝ) * (a (i+1) : ℝ) / (a (i+2) : ℝ)^2 := by
      calc
        _ ≤ 2 * (12*(a i : ℝ)*(a (i+1) : ℝ)*(T/(a (i+2) : ℝ))^2) := by gcongr
        _ = _ := by ring
    have e := cost hcl hc hxy w hp (h₂.trans hu)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hb.ne',
        log_mul (by positivity) ha.ne', log_pow] at e
    norm_num at e
    unfold Q
    rw [P_step a (i+2), P_step a (i+1), P_step a i]
    linarith


theorem Admissible.controls (h : Admissible a) (ht : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ (∀ i, Q a K (i+1) ≤ 3 * Q a K i) ∧
    (∀ i, Good a T i → Good a T (i+1) → Q a K (i+2) ≤ 3 * Q a K i) ∧
    ∀ i, Good a T i → Good a T (i+1) → Good a T (i+2) → Local (Q a K) i := by
  obtain ⟨C, hc, hcl⟩ := h.clears
  let D := log C + log (2*R a 0)
  let E := log C + log (4*T^2)
  let F := log C + log (16*T)
  let G := log C + log (24*T^2)
  let K := 1 + |D| + |E| + |F| + |G|
  have hK : 0 < K := by unfold K; positivity
  have hh : D ≤ 2*K ∧ E ≤ 2*K ∧ F ≤ 2*K ∧ G ≤ 2*K := by
    unfold K
    have := abs_nonneg D
    have he := abs_nonneg E
    have hf := abs_nonneg F
    have hg := abs_nonneg G
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_abs_self D, le_abs_self E,
      le_abs_self F, le_abs_self G]
  refine ⟨K, hK, fun i => ?_, fun i g₀ g₁ => ?_, fun i g₀ g₁ g₂ => ?_⟩
  · obtain ⟨X,Y,hxy,he⟩ := hcl i
    exact crude h hc hxy he hh.1
  · obtain ⟨X,Y,hxy,he⟩ := hcl i
    exact two_step h hc ht hxy he g₀ g₁ hh.2.1
  · obtain ⟨X,Y,hxy,he⟩ := hcl i
    exact ⟨two_step h hc ht hxy he g₀ g₁ hh.2.1,
      three_step h hc ht hxy he g₂ hh.2.2.1 hh.2.2.2⟩

end Shifted
