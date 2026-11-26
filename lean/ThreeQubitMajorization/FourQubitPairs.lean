import Mathlib.Tactic

namespace ThreeQubitMajorization.FourQubitPairs

/-- Contribution of a complementary pair of signs to the lower spectral tail. -/
def clipped (x : ℝ) : ℝ := min 1 |x|

private theorem clip_le_of_nonneg {x : ℝ} (h : 0 ≤ x) : clipped x ≤ x := by
  simpa [clipped, abs_of_nonneg h] using (min_le_right (1 : ℝ) |x|)

private theorem clip_le_of_nonpos {x : ℝ} (h : x ≤ 0) : clipped x ≤ -x := by
  simpa [clipped, abs_of_nonpos h] using (min_le_right (1 : ℝ) |x|)

private theorem clip_le_one (x : ℝ) : clipped x ≤ 1 := min_le_left _ _

/-- The eight complementary sign pairs, with one sign fixed to be positive. -/
def tail (a b c d : ℝ) : ℝ :=
  clipped (a+b+c+d) + clipped (a+b+c-d) + clipped (a+b-c+d) + clipped (a+b-c-d) +
  clipped (a-b+c+d) + clipped (a-b+c-d) + clipped (a-b-c+d) + clipped (a-b-c-d)

/-- All four biases can be arranged in decreasing order because the sign sum
is permutation invariant. The bound holds for the entire real parameter range. -/
theorem four_bias_tail {a b c d : ℝ} (hd : 0 ≤ d) (hcd : d ≤ c) (hbc : c ≤ b)
    (hab : b ≤ a) (ha : a ≤ 1/2) : tail a b c d ≤ 5 := by
  unfold tail
  have u₁ := clip_le_of_nonneg (x := a+b+c+d) (by linarith)
  have u₂ := clip_le_of_nonneg (x := a+b+c-d) (by linarith)
  have u₃ := clip_le_of_nonneg (x := a+b-c+d) (by linarith)
  have u₄ := clip_le_of_nonneg (x := a+b-c-d) (by linarith)
  have u₅ := clip_le_of_nonneg (x := a-b+c+d) (by linarith)
  have u₆ := clip_le_of_nonneg (x := a-b+c-d) (by linarith)
  rcases le_total 0 (a-b-c-d) with h | h
  · have u₇ := clip_le_of_nonneg (x := a-b-c+d) (by linarith)
    have u₈ := clip_le_of_nonneg h
    linarith
  · have u₈ := clip_le_of_nonpos h
    rcases le_total 0 (a-b-c+d) with h' | h'
    · have u₇ := clip_le_of_nonneg h'
      linarith [clip_le_one (a+b+c+d)]
    · have u₇ := clip_le_of_nonpos h'
      linarith [clip_le_one (a+b+c+d), clip_le_one (a+b+c-d)]

theorem four_bias_tail_sharp : tail (1/2) (1/2) (1/2) (1/2) = 5 := by
  norm_num [tail, clipped]

end ThreeQubitMajorization.FourQubitPairs
