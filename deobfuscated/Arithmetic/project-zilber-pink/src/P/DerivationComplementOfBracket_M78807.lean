module
public import P.EstimateAddLimitLeTranslate_M77331
public import P.Core_M98024
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegration_1
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

theorem derivation_complement_of_bracket (v : OnePoint K) : (projective_point_matrix v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [projective_point_matrix, Matrix.det_fin_two]

theorem projective_cross_products_ne {v w : OnePoint K} (h : v ≠ w) :
    projective_point_matrix v 0 0 * projective_point_matrix w 0 1 ≠ projective_point_matrix v 0 1 * projective_point_matrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [projective_point_matrix, eq_comm]

structure FinsetEnumeration (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem enumeration_of_equiv_fin (N : Finset (OnePoint K)) : FinsetEnumeration N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun wed_100 => ⟨N.equivFin ⟨v, wed_100⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem FinsetEnumeration.trace_dual_embedding_orthogonality {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : FinsetEnumeration N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

def tra_117 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_bounded_integral_filtration (z v) (R v)) : Data_1 M k where
  g v := projective_point_matrix (nd v)
  det _ := derivation_complement_of_bracket _
  exists_uniform_weight_relation _ _ h := projective_cross_products_ne (inj.ne h)
  z := z
  R := R
  int := int

def model_configuration_size (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedSiegelFamilyData M) : ℝ :=
  ∑ v, 𝔟.estimate_of_single_depth_weight (projective_point_matrix (nd v)) (z v) - 𝔟.coefficient_bound_of_algebraic_independence

theorem transform_preserves_model_size {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_bounded_integral_filtration (z v) (R v)) (𝔟 : SaturatedSiegelFamilyData M) : (tra_117 inj z R int).model_configuration_size 𝔟 = model_configuration_size nd z 𝔟 :=
  congrArg (· - 𝔟.coefficient_bound_of_algebraic_independence) <| Finset.sum_congr rfl fun v _ =>
    (SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration (derivation_complement_of_bracket (nd v)) 𝔟 (int v)).symm

def scale_element (θ : ℝ) (z : M.F) : M.F := (z.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos

theorem shifted_step_apply (θ : ℝ) (z : M.F) (a : ℝ) : (scale_element θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [scale_element]

theorem bounded_filtration_scale {z : M.F} {R : ℝ} (h : z.BoundedFiltration R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_bounded_integral_filtration (scale_element θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [shifted_step_apply, shifted_step_apply, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shifted_step_apply]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem projective_weight_scale (𝔟 : SaturatedSiegelFamilyData M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.estimate_of_single_depth_weight (projective_point_matrix v) (scale_element θ z) := fun θ θ' hθ =>
  SaturatedSiegelFamilyData.single_depth_estimate_mono (derivation_complement_of_bracket v) 𝔟 fun a => by
    simpa only [shifted_step_apply] using z.anti (by linarith)

private theorem indexed_projective_weight_scale (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedSiegelFamilyData M) :
    Monotone fun θ => ∑ v, 𝔟.estimate_of_single_depth_weight (projective_point_matrix (nd v)) (scale_element θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => projective_weight_scale 𝔟 (nd v) (z v) hθ

theorem interval_integrable_scaled_depth_weight_1 (𝔟 : SaturatedSiegelFamilyData M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.estimate_of_single_depth_weight (projective_point_matrix v) (scale_element θ z)) volume 0 1 :=
  (projective_weight_scale 𝔟 v z).intervalIntegrable

theorem interval_integrable_scaled_depth_weight (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedSiegelFamilyData M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.estimate_of_single_depth_weight (projective_point_matrix (nd v)) (scale_element θ (z v))) volume 0 1 :=
  (indexed_projective_weight_scale nd z 𝔟).intervalIntegrable

theorem interval_integrable_scaled_size (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedSiegelFamilyData M) :
    IntervalIntegrable (fun θ => model_configuration_size nd (fun v => scale_element θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (indexed_projective_weight_scale nd z 𝔟 hθ) _

theorem configuration_size_eq_integral (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedSiegelFamilyData M) :
    model_configuration_size nd z 𝔟 = ∫ θ in (0 : ℝ)..1, model_configuration_size nd (fun v => scale_element θ (z v)) 𝔟 := by
  simp [model_configuration_size, intervalIntegral.integral_sub (interval_integrable_scaled_depth_weight nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => interval_integrable_scaled_depth_weight_1 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => SaturatedSiegelFamilyData.depth_weight_eq_interval_integral (derivation_complement_of_bracket _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M}

theorem configuration_size_add_le (inj : Function.Injective nd) (hz : ∀ v, (z v).BoundedFiltration R) (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    model_configuration_size nd z 𝔟 + model_configuration_size nd z h_loc_9128 ≤ model_configuration_size nd z (𝔟.polynomial_matrix_induction_step h_loc_9128) + model_configuration_size nd z (𝔟.log_quadratic_bound h_loc_9128) := by
  have I := interval_integrable_scaled_size nd z
  simp only [configuration_size_eq_integral nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [transform_preserves_model_size] using (tra_117 inj _ _ fun v => bounded_filtration_scale (hz v) hθ).configuration_size_add_le h h'

theorem configuration_size_adjoint_bound {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).BoundedFiltration R)
    (hz' : ∀ v, (d.adjoint_sub_eq_smul_imaginary_unit (z v)).BoundedFiltration R) (h : 𝔟.polynomial_measure_principle) :
    model_configuration_size nd z 𝔟 ≤ model_configuration_size nd (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) (𝔟.siegel_value_le_of_polynomial_map d) := by
  rw [configuration_size_eq_integral, configuration_size_eq_integral]
  refine intervalIntegral.integral_mono_on zero_le_one (interval_integrable_scaled_size _ _ _)
    (interval_integrable_scaled_size _ _ _) fun θ hθ => ?_
  simpa only [transform_preserves_model_size] using (tra_117 inj _ _ fun v => bounded_filtration_scale (hz v) hθ).configuration_size_adjoint_bound d
    (tra_117 inj _ _ fun v => bounded_filtration_scale (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : ThresholdIndexedPath K)

omit [Infinite K] in
theorem valuation_condition_zero : Λ.Q 0 = 1 := by simp [ThresholdIndexedPath.Q]
omit [Infinite K] in
theorem orbit_scale_recurrence (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [ThresholdIndexedPath.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem specialization_injective_1 (f : ℕ) : Function.Injective (Λ.coordinate_derivative_of_simple_root f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def finite_model_statistic (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) : ℝ :=
  ∑ v ∈ N, 𝔟.backward_orbit_weight_1 Λ f v (z v) - 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem FinsetEnumeration.finite_statistic_eq_div (hN : FinsetEnumeration N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) :
    finite_model_statistic Λ N z f 𝔟 = model_configuration_size (Λ.coordinate_derivative_of_simple_root f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [finite_model_statistic, model_configuration_size, SaturatedSiegelFamilyData.backward_orbit_weight_1, sub_div, Finset.sum_div, hN.trace_dual_embedding_orthogonality]
  rfl

theorem finite_model_statistic_estimate (hz : ∀ v, (z v).BoundedFiltration R) (f : ℕ) (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    finite_model_statistic Λ N z f 𝔟 + finite_model_statistic Λ N z f h_loc_9128 ≤ finite_model_statistic Λ N z f (𝔟.polynomial_matrix_induction_step h_loc_9128) + finite_model_statistic Λ N z f (𝔟.log_quadratic_bound h_loc_9128) := by
  have hE := enumeration_of_equiv_fin N
  simp only [hE.finite_statistic_eq_div Λ z f, ← add_div]
  gcongr ?_ / _
  exact configuration_size_add_le ((specialization_injective_1 Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem bounded_filtration_adjoint_difference {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') {y : M.F} (h : y.BoundedFiltration R) : (d.adjoint_sub_eq_smul_imaginary_unit y).BoundedFiltration R :=
  ⟨fun a ha => (congrArg (d.transfer_invariant_valuation_predicate Unit) (h.low a ha)).trans (d.top_valuation_decomposition Unit),
    fun a ha => (congrArg (d.transfer_invariant_valuation_predicate Unit) (h.high a ha)).trans d.valuation_transfer_bot⟩

theorem statistic_transport {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (hz : ∀ v, (z v).BoundedFiltration R) (f : ℕ) (h : 𝔟.polynomial_measure_principle) :
    finite_model_statistic Λ N z f 𝔟 ≤ finite_model_statistic Λ N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) f (𝔟.siegel_value_le_of_polynomial_map d) := by
  have hE := enumeration_of_equiv_fin N
  rw [hE.finite_statistic_eq_div Λ z f, hE.finite_statistic_eq_div Λ _ f]
  gcongr
  simpa only [Fin_101.MeasurePreservingSubmoduleMap.action_smul] using configuration_size_adjoint_bound d ((specialization_injective_1 Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => bounded_filtration_adjoint_difference d ((hz _).smul (Λ.Q f))) h

end PolynomialIntegration_1
end weighted_atlas_transform
end Ari_102
