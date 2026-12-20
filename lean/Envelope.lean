/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Growth

/-!
The definition below is copied from the Formal Conjectures statement for
Erdős 265. See NOTICE for the revision. No proposed answers or unproved
declarations from that project are imported.
-/

open Filter Real
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

variable {a : ℕ → ℕ}

private theorem remove_one (f : ℕ → ℝ) (q t : ℚ) (hf : HasSum f (q : ℝ))
    (ht : f 0 = (t : ℝ)) :
    HasSum (fun n => f (n+1)) ((q-t : ℚ) : ℝ) := by
  simpa only [Rat.cast_sub, Finset.sum_range_one, ht] using (hasSum_nat_add_iff' 1).mpr hf

theorem shift (h : IsRationalPairSequence a) :
    Shifted.Admissible (fun n => a (n+1)) := by
  obtain ⟨hm, ha, ⟨q,hq⟩, ⟨v,hv⟩⟩ := h
  have hs : Function.support (Shifted.shifted a) ⊆ {n | a n ≠ 1} := by
    intro n hn he
    exact hn (by simp [Shifted.shifted, he])
  have ht : HasSum (Shifted.shifted a) (v : ℝ) :=
    (hasSum_subtype_iff_of_support_subset hs).mp hv
  refine ⟨fun _ _ h' => hm (Nat.add_lt_add_right h' _), ?_, ?_, ?_⟩
  · intro n
    have := hm (Nat.zero_lt_succ n)
    exact Nat.succ_le_of_lt (ha.trans_lt this)
  · refine ⟨q-1/(a 0 : ℚ), ?_⟩
    exact remove_one _ q _ hq (by simp)
  · refine ⟨v-1/((a 0 : ℚ)-1), ?_⟩
    exact remove_one _ v _ ht (by simp [Shifted.shifted])

/-- A necessary restriction on the right-hand side of the main Formal
Conjectures question. The function f need not be increasing. -/
theorem envelope_bound (f : ℕ → ℕ)
    (attained : ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧ ∀ᶠ n in atTop, f n ≤ a n)
    (b : ℝ) (hb : 1 < b) (he : 2*b^3 = 3*b^2 + 1) :
    (∃ C : ℝ, 0 < C ∧ ∃ᶠ n in atTop, (f n : ℝ) ≤ exp (C*b^n)) ∧
    (∀ c p : ℝ, 0 < c → 1 < p → (∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≤ (f n : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (f n : ℝ) ≤ exp (C*b^n)) := by
  obtain ⟨a, ha, hf⟩ := attained
  have h := shift ha
  have hl : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (a (n+1) : ℝ) := by
    filter_upwards [hf] with n hn
    exact_mod_cast hn.trans (ha.1.monotone (Nat.le_succ n))
  constructor
  · obtain ⟨C, hC, hr⟩ := Shifted.frequently_ceiling h hb he
    refine ⟨C, hC, (hr.and_eventually hl).mono (fun n hn => ?_)⟩
    exact hn.2.trans ((log_le_iff_le_exp (h.pos n)).mp hn.1)
  · intro c p hc hp hu
    have hl' : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≤ (a (n+1) : ℝ) := by
      filter_upwards [hu, hl] with n hx hy
      exact hx.trans hy
    obtain ⟨C, hC, hr⟩ := Shifted.polynomial_ceiling h hb he hc hp hl'
    refine ⟨C, hC, ?_⟩
    filter_upwards [hl] with n hn
    exact hn.trans ((log_le_iff_le_exp (h.pos n)).mp (hr n))

end Erdos265
