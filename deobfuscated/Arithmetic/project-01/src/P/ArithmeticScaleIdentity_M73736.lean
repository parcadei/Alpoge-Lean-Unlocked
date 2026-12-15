import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem log_scale_bounds_3 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ∧
      z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ z / 2 + Real.log 2 := by
  have hm : ArithmeticScaleData.encard_ge_of_short_vector z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ ArithmeticScaleData.encard_ge_of_short_vector z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have h_loc_12911 : (ArithmeticScaleData.encard_ge_of_short_vector z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have h_loc_22616 : Real.exp (z / 2) < ArithmeticScaleData.encard_ge_of_short_vector z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have exh_100 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) h_loc_12911
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ ArithmeticScaleData.encard_ge_of_short_vector z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem arithmetic_scale_identity (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (ArithmeticScaleData.complex_matrix_reduction_consequences x p z).card ≤ 2 ^ p
  | 0, z => by simp [ArithmeticScaleData.complex_matrix_reduction_consequences]
  | p + 1, z => by
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (arithmetic_scale_identity x p _) (arithmetic_scale_identity x p _))

private theorem iterated_scale_bounds {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_scale_bounds_3 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem finite_log_sum_bound : finite_arithmetic_structure := by
  intro x p z hx hz
  refine ⟨arithmetic_scale_identity x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := iterated_scale_bounds hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
