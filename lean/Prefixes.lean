import Dense

/-!
Finite prefixes are extended by entire blocks. The infinite sequence
will use the compatible prefixes, without choosing any infinite sums
before the construction has been completed.
-/

noncomputable section
namespace Spikes
open Real Finset

def X : ℝ := 1/100
def Y : ℝ := 1/10^12

structure Pref where
  a : ℕ → ℕ
  n : ℕ
  last : ℕ
  x : ℝ
  y : ℝ
  low : ∀ i, i < n → 2 ≤ a i
  high : ∀ i, i < n → a i ≤ last
  inc : ∀ i j, i < j → j < n → a i < a j
  ready : Ready last x y
  first : ∑ i ∈ range n, 1/(a i : ℝ) = X-x
  second : ∑ i ∈ range n, 1/((a i : ℝ)-1) = X+Y-(x+y)

def start : Pref where
  a := fun _ => 0
  n := 0
  last := 1
  x := X
  y := Y
  low := by simp
  high := by simp
  inc := by simp
  ready := by constructor <;> norm_num [X,Y]
  first := by simp
  second := by simp

structure Ext (p q : Pref) : Prop where
  le : p.n ≤ q.n
  eq : ∀ i, i < p.n → q.a i = p.a i

theorem Ext.refl (p : Pref) : Ext p p := ⟨le_rfl, fun _ _ => rfl⟩
theorem Ext.trans {p q r : Pref} (h : Ext p q) (g : Ext q r) : Ext p r :=
  ⟨h.le.trans g.le, fun i hi => (g.eq i (hi.trans_le h.le)).trans (h.eq i hi)⟩

private def extend (p : Pref) (k i : ℕ) :=
  if i < p.n then p.a i else k+(i-p.n)+1

private theorem extend_old (p : Pref) (k i : ℕ) (hi : i < p.n) :
    extend p k i = p.a i := ite_eq_left hi

private theorem extend_new (p : Pref) (k i : ℕ) :
    extend p k (p.n+i) = k+i+1 := by
  simp [extend, Nat.not_lt_of_ge (Nat.le_add_right p.n i)]

private theorem sum_append (p : Pref) (k d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (p.n+d), f (extend p k i) =
    ∑ i ∈ range p.n, f (p.a i) + ∑ i ∈ range d, f (k+i+1) := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => congrArg f (extend_old p k i (mem_range.mp hi))
  · exact sum_congr rfl fun i _ => congrArg f (extend_new p k i)

theorem append (p : Pref) (k d : ℕ) (hk : p.last ≤ k)
    (hr : Ready (k+d) (p.x-harm k d) (p.y-diff k d)) :
    ∃ q : Pref, Ext p q ∧ q.n = p.n+d ∧ q.x = p.x-harm k d ∧
      q.y = p.y-diff k d ∧ q.a p.n = k+1 := by
  have hk₁ := p.ready.start.trans hk
  have hl (i : ℕ) (hi : i < p.n+d) : 2 ≤ extend p k i := by
    unfold extend
    split
    · exact p.low _ (by assumption)
    · omega
  have hh (i : ℕ) (hi : i < p.n+d) : extend p k i ≤ k+d := by
    unfold extend
    split
    · exact (p.high _ (by assumption)).trans (by omega)
    · omega
  have hm (i j : ℕ) (hij : i < j) (_ : j < p.n+d) : extend p k i < extend p k j := by
    by_cases hj : j < p.n
    · rw [extend_old p k _ (hij.trans hj), extend_old p k _ hj]
      exact p.inc i j hij hj
    unfold extend
    rw [ite_eq_right hj]
    split
    · have h₀ := p.high i (by assumption)
      omega
    · omega
  have hf : ∑ i ∈ range (p.n+d), 1/(extend p k i : ℝ) = X-(p.x-harm k d) := by
    rw [sum_append p k d (fun m => 1/(m : ℝ)), p.first]
    have ha : ∑ i ∈ range d, 1/((k+i+1 : ℕ) : ℝ) = harm k d := by
      simp only [harm, Nat.cast_succ]
    rw [ha]
    ring
  have hs : ∑ i ∈ range (p.n+d), 1/((extend p k i : ℝ)-1) =
      X+Y-(p.x-harm k d+(p.y-diff k d)) := by
    rw [sum_append p k d (fun m => 1/((m : ℝ)-1)), p.second]
    have ha : ∑ i ∈ range d, 1/(((k+i+1 : ℕ) : ℝ)-1) = harm k d + diff k d := by
      rw [diff_sum]
      unfold harm
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_succ, add_sub_cancel_right]
      ring
    rw [ha]
    ring
  refine ⟨⟨extend p k, p.n+d, k+d, p.x-harm k d, p.y-diff k d,
    hl, hh, hm, hr, hf, hs⟩, ⟨Nat.le_add_right p.n d, extend_old p k⟩, rfl, rfl, rfl, ?_⟩
  exact extend_new p k 0


theorem boost (p : Pref) (m : ℕ) :
    ∃ q : Pref, Ext p q ∧ q.n = p.n+m ∧ q.x ≤ p.x ∧
      (3/2)^m * score p.y ≤ score q.y := by
  induction m with
  | zero => exact ⟨p, Ext.refl p, rfl, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq, hn, hx, hs⟩ := ih
    obtain ⟨k, hk, hr, hq', hg, _⟩ := fast q.ready
    obtain ⟨r, e, n, x, y, _⟩ := append q k 1 hk hr
    refine ⟨r, hq.trans e, by omega, ?_, ?_⟩
    · rw [x]
      exact hq'.trans hx
    · rw [y, pow_succ]
      linarith

def base (k : ℕ) : ℝ := 3/2 - 1/((k : ℝ)+3)

theorem base_bounds (k : ℕ) : 1 < base k ∧ base k < 3/2 := by
  have hc : 0 < (k : ℝ)+3 := by positivity
  have hd : 1/((k : ℝ)+3) < 1/2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  unfold base
  constructor <;> linarith [one_div_pos.mpr hc]

structure Stage (k : ℕ) (p q : Pref) : Prop where
  extends_prefix : Ext p q
  longer : p.n < q.n
  smaller : q.x ≤ (7/8)*p.x
  spike : ∃ i : ℕ, p.n ≤ i ∧ i < q.n ∧
    ((k : ℝ)+1) * (base k)^i ≤ log (q.a i : ℝ)

/-- First extend the prefix far enough for the desired spike. Then append
a dense block so that the reciprocal residuals will tend to zero. -/
theorem stage (k : ℕ) (p : Pref) : ∃ q, Stage k p q := by
  have hb : 0 < base k := zero_lt_one.trans (base_bounds k).1
  have hdiv : 1 < (3/2)/base k :=
    (lt_div_iff₀ hb).mpr (by rw [one_mul]; exact (base_bounds k).2)
  have hp := p.ready.score_pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (2*((k : ℝ)+1)*(base k)^p.n / score p.y) hdiv
  rw [div_pow, div_lt_div_iff₀ hp (by positivity)] at hm
  obtain ⟨q, eq, nq, xq, yq⟩ := boost p m
  obtain ⟨a, ha, hr, hq, _, hs⟩ := fast q.ready
  obtain ⟨r, er, nr, xr, _, ar⟩ := append q a 1 ha hr
  obtain ⟨c, d, hc, hd, ht, hm'⟩ := dense r.ready
  obtain ⟨u, eu, nu, xu, _, _⟩ := append r c d hc ht
  refine ⟨u, eq.trans (er.trans eu), by omega, ?_, q.n, eq.le, by omega, ?_⟩
  · rw [xu]
    linarith
  · rw [eu.eq q.n (by omega), ar]
    rw [nq, pow_add]
    linarith only [hm, yq, hs]

end Spikes
