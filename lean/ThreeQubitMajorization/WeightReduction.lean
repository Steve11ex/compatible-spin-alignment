import Mathlib.Tactic

namespace ThreeQubitMajorization.WeightReduction

/-- The difference determining the order of the excitation at i and its opposite pair.
The actual difference of the aligned diagonal entries is t times this quantity. -/
def crossing (t c u v rest : ℝ) := (1-t)*c + rest + v - t*u

theorem match_weights {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ min u v ∧ u = min u v + max (u-v) 0 ∧ v = min u v + max (v-u) 0 := by
  refine ⟨le_min hu hv, ?_⟩
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    constructor <;> linarith
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    constructor <;> linarith

theorem matched_order {u v u' v' : ℝ} (h : v-u ≤ v'-u') :
    max (v-u) 0 ≤ max (v'-u') 0 ∧ max (u'-v') 0 ≤ max (u-v) 0 :=
  ⟨max_le_max_right 0 h, max_le_max_right 0 (by linarith)⟩

theorem single_excess_unique {t x y z : ℝ} (ht : t ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y+z < t*x) :
    t*y ≤ x+z ∧ t*z ≤ x+y := by
  have hx' : t*x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hx]
  have hy' : t*y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hy]
  have hz' : t*z ≤ z := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hz]
  constructor <;> linarith

/-- Exact split for the only crossing at the fourth Ky Fan prefix. The balanced
singleton part is tied at site i; both other single excitations dominate their
opposite pairs. The residual crossing is exactly the original one. -/
theorem fourth_prefix_split {t x y z : ℝ} (ht : 0 < t) (h1 : t ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hexcess : y+z < t*x) (c v : ℝ) :
    ∃ (balanced excess : ℝ), 0 ≤ balanced ∧ 0 ≤ excess ∧ x = balanced+excess ∧
      crossing t 0 balanced 0 (y+z) = 0 ∧
      0 ≤ crossing t 0 y 0 (balanced+z) ∧ 0 ≤ crossing t 0 z 0 (balanced+y) ∧
      crossing t c x v (y+z) = crossing t c excess v 0 := by
  let b := (y+z)/t
  have hb : 0 ≤ b := div_nonneg (add_nonneg hy hz) ht.le
  have hb' : b*t = y+z := div_mul_cancel₀ _ ht.ne'
  have hb_le : b ≤ x := (div_le_iff₀ ht).mpr (by linarith)
  have ht_b : t*b ≤ b := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb]
  have ht_y : t*y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hy]
  have ht_z : t*z ≤ z := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hz]
  refine ⟨b, x-b, hb, sub_nonneg.mpr hb_le, by ring, ?_, ?_, ?_, ?_⟩ <;>
    unfold crossing <;> nlinarith

end ThreeQubitMajorization.WeightReduction
