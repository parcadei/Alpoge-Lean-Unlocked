module
public import P.ExistsFiniteFiberOffExceptionalSet_M82523
import P.IntegrableStepSubIndicator_M81303

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace TranscendentalParameter
variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F)
theorem exists_eventual_residue_bound {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ dist η (c'.backward_orbit_parameter Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((PolynomialIntegrals_3.eventually_exists_backward_orbit_approx ξ hε).and
    (PolynomialIntegrals_3.eventually_exists_backward_orbit_approx η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem exists_ratio_le_bound_add_epsilon (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ ξ.coefficient_bound_of_algebraic_independence + ε :=
  ((eventually_ge_atTop f₀).and (PolynomialIntegrals_3.exists_ratio_le_parameter_add_epsilon h hε)).exists
theorem ideal_tuple_le_liminf (x : ℕ → TranscendentalParameter Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.ideal_tuple_condition ≤ liminf (fun n => (x n).ideal_tuple_condition) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (PolynomialIntegrals_3.lower_semicontinuous_ideal_condition ξ d hd)).mono fun _ => le_of_lt)
theorem period_action_permutation : (ξ.exi_113 s).exists_computable_theta_level = ξ.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ ξ
theorem integrality_invariant_under_modification_1 : isi_100 (ξ.exi_113 s) = isi_100 ξ := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2
theorem polynomial_criterion_smul (a : ℝ≥0) : (a • ξ).exi_113 s = a • ξ.exi_113 s := Mri_100.filtration_map_smul_1 _ _ _ a ξ
theorem bilinear_form_le_specialization : matrix_family_bilinear_form ξ η ≤ matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s) := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ η).1
theorem controlled_differential_dist_le : dist (ξ.exi_113 s) (η.exi_113 s) ≤ dist ξ η := by
  simpa [TranscendentalParameter.exi_113] using (Mri_100.lipschitz_with_one_pullback (IterateGrowthBounds.ev s) (IterateGrowthBounds.eval_aeval_eq s) (IterateGrowthBounds.top_filtration_apply s)).dist_le_mul ξ η
theorem tendsto_specialized_pairing : Tendsto (fun s => matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s)) cofinite (𝓝 (matrix_family_bilinear_form ξ η)) :=
  Mri_100.bilinear_form_tendsto (fun s : OnePoint K => IterateGrowthBounds.ev (Λ := Λ) (M := M) s) IterateGrowthBounds.eval_aeval_eq IterateGrowthBounds.top_filtration_apply
    IterateGrowthBounds.tendsto_inf_1 ξ η
theorem fiber_add (h : matrix_family_bilinear_form (ξ.exi_113 s) (η.exi_113 s) ≤ matrix_family_bilinear_form ξ η) : exi_113 (ξ ⊞₂ η) s = ξ.exi_113 s ⊞₂ η.exi_113 s :=
  Mri_100.transfer_cone_add _ _ _ ξ η (h.antisymm (bilinear_form_le_specialization ξ η s))
theorem ext_of_fiber_eq (h : ∀ s, ξ.exi_113 s = η.exi_113 s) : ξ = η :=
  Mri_100.ext (funext fun a => IterateGrowthBounds.ext fun s => congrArg (Mri_100.step · a) (h s))
theorem recover_lattice_coordinate : (algebraic_relation_of_cofinite_specializations Λ z).exi_113 s = z := Mri_100.ext (funext fun a => (Mri_100.map_filtration_step _ _ _ _ a).trans rfl)
theorem bilinear_form_eq_of_frame : matrix_family_bilinear_form (algebraic_relation_of_cofinite_specializations Λ z) (algebraic_relation_of_cofinite_specializations Λ z') = matrix_family_bilinear_form z z' := Mri_100.bilinear_form_transfer _ _ _ (fun a b => IterateGrowthBounds.specialization_inf a b) z z'
theorem filtration_transform_smul (a : ℝ≥0) : algebraic_relation_of_cofinite_specializations Λ (a • z) = a • algebraic_relation_of_cofinite_specializations Λ z := Mri_100.filtration_map_smul_1 _ _ _ a z
theorem specialization_relation_vanishes : (algebraic_relation_of_cofinite_specializations Λ z).ideal_tuple_condition = 0 :=
  (lintegral_congr fun a => IterateGrowthBounds.coefficient_bound_eq_zero (z.step a)).trans lintegral_zero
end TranscendentalParameter
namespace FixedPairDecomposition
variable (c c' : FixedPairDecomposition M) (f : ℕ)
theorem specialization_field_range (s : OnePoint K) : (c.backward_orbit_parameter Λ f).exi_113 s = c.exi_113 (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s)) :=
  Mri_100.ext (funext fun a => (Mri_100.map_filtration_step _ _ _ _ a).trans rfl)
theorem orbit_parameter_distance : matrix_family_bilinear_form (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) = c.polynomial_measure_constant c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [ThresholdIndexedPath.specialization_up] using congrArg (Λ.coordinate_derivative_of_simple_root f) e
  have lim := (TranscendentalParameter.tendsto_specialized_pairing (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f)).comp inj.tendsto_cofinite
  rw [FixedPairDecomposition.polynomial_measure_constant]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [specialization_field_range, ThresholdIndexedPath.specialization_up]
  rfl
theorem depth_weight_eq_scaled_quotient (s : OnePoint K) (z : M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (c.backward_orbit_parameter Λ f) = c.estimate_of_single_depth_weight (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [ThresholdIndexedPath.Q, Λ.q_pos.ne']
  set g := projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s)
  have e : ∀ a, (c.step a).estimate_of_single_depth_weight g (Λ.Q f • z) = IterateGrowthBounds.estimate_of_single_depth_weight s z ((c.backward_orbit_parameter Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, FixedPairDecomposition.backward_orbit_parameter, IterateGrowthBounds.single_depth_weight_gen, SaturatedSiegelFamilyData.backward_orbit_weight_1, hQ]
  have algebraic_relation_of_cofinite_specializations : ∀ a S, c.step a = SaturatedSiegelFamilyData.const S → (SaturatedSiegelFamilyData.const S).estimate_of_single_depth_weight g (Λ.Q f • z) = Λ.Q f * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [FixedPairDecomposition.backward_orbit_parameter, PolynomialIntegrals_3.generator_eq_specialization_relation hS, IterateGrowthBounds.single_depth_eq_pairing, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (algebraic_relation_of_cofinite_specializations a₀ ⊤ h₀).trans (by rw [Mri_100.pairing_top_eq])
  have bot : (SaturatedSiegelFamilyData.const ⊥ : SaturatedSiegelFamilyData M).estimate_of_single_depth_weight g (Λ.Q f • z) = 0 := by simp [algebraic_relation_of_cofinite_specializations a₁ ⊥ h₁, Mri_100.residual_bot]
  have eq : ∀ a, IterateGrowthBounds.estimate_of_single_depth_weight s z ((c.backward_orbit_parameter Λ f).step a) - (if a ≤ 0 then IterateGrowthBounds.estimate_of_single_depth_weight s z (⊤ : IterateGrowthBounds Λ M) else
      0) =
      ((c.step a).estimate_of_single_depth_weight g (Λ.Q f • z) - if a ≤ 0 then (SaturatedSiegelFamilyData.const ⊤ : SaturatedSiegelFamilyData M).estimate_of_single_depth_weight g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
      split_ifs <;> simp [sub_div, hQ]
  have int := (PolynomialIntegrals_3.integrable_step_sub_indicator_2 c (fun b => b.estimate_of_single_depth_weight g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree_eq_integral_2 (int.congr (ae_of_all _ fun a => (eq a).symm)), FixedPairDecomposition.estimate_of_single_depth_weight, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, Mri_100.residue_weight_eq_succ]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem orbit_coefficient_bound_le_div : (c.backward_orbit_parameter Λ f).transcendental_parameter_condition ∧ (c.backward_orbit_parameter Λ f).coefficient_bound_of_algebraic_independence ≤ c.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  have le : (c.backward_orbit_parameter Λ f).ideal_tuple_condition ≤ ENNReal.ofReal (c.coefficient_bound_of_algebraic_independence / Λ.Q f) := by
    rw [FixedPairDecomposition.coefficient_bound_of_algebraic_independence, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((PolynomialIntegrals_3.integrable_step_coefficient
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).algebraic_independence_coefficient_bound_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => IterateGrowthBounds.generator_bound_le_div f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).algebraic_independence_coefficient_bound_nonneg) (Λ.Q f).coe_nonneg) le⟩
end FixedPairDecomposition
end weighted_atlas_transform
end Ari_102
