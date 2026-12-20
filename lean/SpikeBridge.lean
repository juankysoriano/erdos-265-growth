import Envelope
import InfiniteSpikes

/-! A subcritical spike result with the Formal Conjectures definition. -/

namespace Erdos265
open Filter Real

/-- One sequence works for every smaller base and every fixed multiplier
in the logarithm. The base-two question is a separate statement. -/
theorem subcritical_spikes :
    ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      ∀ b : ℝ, 1 ≤ b → b < 3/2 → ∀ c : ℝ, 1 < c →
        ∃ᶠ n : ℕ in atTop, c ^ (b^n) < (a n : ℝ) := by
  obtain ⟨a, h, ha, hx, hy, hs⟩ := Spikes.prescribed_spikes
  have hp (n : ℕ) : 2 ≤ a n := ha.trans (h.monotone (Nat.zero_le _))
  have ht : Function.support (fun i : ℕ => 1/((a i : ℝ)-1)) ⊆ {n | a n ≠ 1} := by
    intro n _
    have := hp n
    exact (by omega : a n ≠ 1)
  refine ⟨a, ⟨h, by omega, ⟨1/100, hx⟩, ⟨1/100+1/10^12, ?_⟩⟩, ?_⟩
  · exact (hasSum_subtype_iff_of_support_subset ht).mpr hy
  intro b hb hu c hc
  apply (hs b hb hu (log c)).mono
  intro n hn
  have hpos : 0 < (a n : ℝ) := by exact_mod_cast (show 0 < a n from
    lt_of_lt_of_le (by norm_num) (hp n))
  rw [rpow_def_of_pos (zero_lt_one.trans hc), ← lt_log_iff_exp_lt hpos]
  exact hn

end Erdos265
