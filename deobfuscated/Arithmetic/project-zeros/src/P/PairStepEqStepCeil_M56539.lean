module
public import P.PairSubspaceProjection_M37875
public import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.IntegralStepSum

open Ari_102 MetricCone

theorem pair_step_eq_step_ceil {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L}
    (hx : ∀ a : ℝ, x.step a = x.step ((⌈a⌉ : ℤ) : ℝ)) (hy : ∀ a : ℝ, y.step a = y.step ((⌈a⌉ : ℤ) : ℝ)) (c : ℝ) :
    (x ⊞₂ y).step c = (x ⊞₂ y).step ((⌈c⌉ : ℤ) : ℝ) := by
  set F : ℝ → L := fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)
  have hanti : Antitone F := fun c₁ c₂ h =>
    iSup_mono fun a => inf_le_inf_left _ (y.anti (by linarith))
  have hlo_102 : ∀ c', F c' ≤ F ((⌈c'⌉ : ℤ) : ℝ) := by
    intro c'
    refine iSup_le fun a => ?_
    refine le_trans ?_ (le_iSup (fun a' => x.step a' ⊓ y.step (((⌈c'⌉ : ℤ) : ℝ) - a')) ((⌈a⌉ : ℤ) : ℝ))
    rw [hx a, hy (c' - a)]
    refine inf_le_inf_left _ (y.anti ?_)
    have h1 := Int.ceil_add_le (c' - a) a
    rw [sub_add_cancel] at h1
    have h2 : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c' - a⌉ : ℤ) : ℝ) + ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    linarith
  apply le_antisymm
  · rw [Mri_100.sum_step_eq_finset_sup x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c' hc' => ?_
    have combined_constant_le : c' < ((⌈c⌉ : ℤ) : ℝ) := hc'
    have hn : ⌈c'⌉ ≤ ⌈c⌉ := Int.ceil_le.mpr combined_constant_le.le
    have nonvanishing_on_closed_ball_of_frequently := Int.ceil_lt_add_one c
    have hnr : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c⌉ : ℤ) : ℝ) := by exact_mod_cast hn
    have exists_normalized_moment_derivative : ((⌈c'⌉ : ℤ) : ℝ) - 1 + c < 2 * c := by linarith
    have has_deriv_at_linear_mul_difference : (((⌈c'⌉ - 1 : ℤ)) : ℝ) < (((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2 := by push_cast; linarith
    have hm : ⌈c'⌉ - 1 < ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ := Int.lt_ceil.mpr has_deriv_at_linear_mul_difference
    have hm' : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌈c'⌉ ≤ ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉)
    calc (x ⊞₂ y).step c ≤ F ((((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2) := by
          rw [Mri_100.sum_step_eq_finset_sup]
          exact iInf₂_le _ (Set.mem_Iio.mpr (by linarith))
      _ ≤ F ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := hlo_102 _
      _ ≤ F ((⌈c'⌉ : ℤ) : ℝ) := hanti hm'
      _ ≤ F c' := hanti (Int.le_ceil c')
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.IntegralStepSum
