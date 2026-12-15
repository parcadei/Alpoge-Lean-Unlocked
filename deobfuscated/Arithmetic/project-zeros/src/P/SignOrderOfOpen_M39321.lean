module

public import P.ScalarFiberConditions_M61046
public import P.MatrixFactorZero_M50049
public import P.UniformizationRowSum_M79874
public import P.RestrictionConditionOfMeasurable_M42304
public import P.ExistsEventuallyZeroProfileMass_M12837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMass_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeMeasureTheory

section Curves_1
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K} [DecidableEq K]

theorem mobius_specialization_invariant (γ : GL (Fin 2) K) (z : M.F) : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z).exists_polynomial_mobius_transform γ = TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z := by
  apply Mri_100.ext
  funext a
  simp only [TranscendentalParameter.exists_polynomial_mobius_transform, TranscendentalParameter.algebraic_relation_of_cofinite_specializations, Mri_100.map_filtration_step]
  exact IterateGrowthBounds.ext fun s => rfl

theorem specialization_pairing_identity (γ : GL (Fin 2) K) (z : M.F) (ξ : TranscendentalParameter Λ M) :
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) (ξ.exists_polynomial_mobius_transform γ) = matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) ξ := by
  have h := (TranscendentalParameter.depth_weight_transform (TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ z) ξ OnePoint.infty z γ).1
  rwa [mobius_specialization_invariant] at h

theorem integral_sq_mobius (γ : GL (Fin 2) K) (ξ : TranscendentalParameter Λ M) : isi_100 (ξ.exists_polynomial_mobius_transform γ) ^ 2 = isi_100 ξ ^ 2 := by
  rw [← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq]
  exact (TranscendentalParameter.depth_weight_transform ξ ξ OnePoint.infty 0 γ).1

theorem mobius_preserves_ideal_condition (γ : GL (Fin 2) K) (ξ : TranscendentalParameter Λ M) : (ξ.exists_polynomial_mobius_transform γ).ideal_tuple_condition = ξ.ideal_tuple_condition :=
  (TranscendentalParameter.depth_weight_transform ξ ξ OnePoint.infty 0 γ).2.1

theorem depth_weight_mobius_action (γ : GL (Fin 2) K) (ξ : TranscendentalParameter Λ M) (s : OnePoint K) (z : M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s z (ξ.exists_polynomial_mobius_transform γ) = TranscendentalParameter.estimate_of_single_depth_weight (γ • s) z ξ :=
  (TranscendentalParameter.depth_weight_transform ξ ξ s z γ).2.2

end Curves_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

theorem one_point_map_some (w : ℤ) : marked_geometric_fiber.field_range_le_of_ratios_generate p (some w) = ((w : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [marked_geometric_fiber.field_range_le_of_ratios_generate, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, exists_intermediate_field_with_indep_generators]

theorem projective_none_eq_infty : marked_geometric_fiber.field_range_le_of_ratios_generate p none = (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) := by
  simp [marked_geometric_fiber.field_range_le_of_ratios_generate, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, exists_intermediate_field_with_indep_generators]

theorem unipotent_matrix_map (v : padic_matrix_set_transform p) :
    ((padic_invertible_matrix v : GL (Fin 2) (padic_matrix_set_transform p)) : Matrix (Fin 2) (Fin 2) (padic_matrix_set_transform p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem residue_action_fixes_infty (v : padic_matrix_set_transform p) : padic_invertible_matrix v • (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, unipotent_matrix_map]
  simp

open Classical in
theorem fiber_range_sub_eq (v₀ w : ℤ) :
    padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p)) • marked_geometric_fiber.field_range_le_of_ratios_generate p (some w) = marked_geometric_fiber.field_range_le_of_ratios_generate p (some (w - v₀)) := by
  rw [one_point_map_some, one_point_map_some, OnePoint.smul_some_eq_ite, unipotent_matrix_map]
  simp [sub_eq_add_neg]

open Classical in
theorem fiber_range_sub_const (v₀ : ℤ) (v : marked_geometric_fiber) :
    padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p)) • marked_geometric_fiber.field_range_le_of_ratios_generate p v = marked_geometric_fiber.field_range_le_of_ratios_generate p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [projective_none_eq_infty]; exact residue_action_fixes_infty _
  | some w => exact fiber_range_sub_eq v₀ w

theorem theta_signed_value_translate (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    theta_signed_value S n a (fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = theta_signed_value S n a Z w := by
  unfold theta_signed_value
  congr 1
  funext ω
  simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul]
  congr 2
  push_cast
  ring

theorem signed_theta_lift {a : SignOrderData r} (ha : sign_order_condition_1 n a) (period_pairing_add_left_1 : denominator_growth_condition p a) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (s : ZMod (p ^ n)) : signed_theta_value S n a (fun ω => exists_unique_power_series_lift s (Z ω)) = signed_theta_value S n a Z := by
  unfold signed_theta_value
  exact triangular_unit_transform S (fun i => ha (Fin.rev i)) (witt_coefficient_submodule_membership.denominator_growth_rev period_pairing_add_left_1) (step_matrix_unitriangular r s).1
    (fun i => by rw [(step_matrix_unitriangular r s).2 i]; exact isUnit_one) int_109

theorem lifted_residue_weight {a : SignOrderData r} (ha : sign_order_condition_1 n a) (period_pairing_add_left_1 : denominator_growth_condition p a) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (v₀ : ℤ) (v : marked_geometric_fiber) :
    optional_residue_weight S n a Z v = optional_residue_weight S n a (fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (signed_theta_lift S ha period_pairing_add_left_1 int_109 _).symm
  | some w => exact (theta_signed_value_translate S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem family_bound_nsmul {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (k : ℕ) : com_125.nonnegative_function_family_bound n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem sign_order_of_open (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U)) := fun _ =>
  family_bound_nsmul (com_125.Cone.PrimeIntegrals_2.prime_projection_estimate hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem denominator_growth_sign_order (γ : ℝ → ℝ≥0) : denominator_growth_condition p (sign_order_data r n γ) := by
  intro i j μ _
  simp only [sign_order_data, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMass_2

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

open Classical in
theorem prime_measure_open_level_bound (hW : com_125.pri_102) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ ima_100 p)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c)
    {η : scalar_extension_condition_1 p W.M} (hη : FixedResidueParameters S n U (fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    FixedResidueParameters S n U Z v₀ c (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (-(v₀ : padic_matrix_set_transform p))) η) := by
  have h_loc_6340 : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, coefficient_level_condition n y → sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero y U) := fun y hy => ArithmeticMatrixMeasure.restriction_condition_of_measurable hy hU.measurableSet hUI
  have hUT : sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U)) := PrimeMass_2.sign_order_of_open hW hU hUI
  refine
    { frobenius_scaling_of_admissible := ?_, fix := ?_, pos := ?_, neg := ?_, norm_sq_eq_step_sum := ?_, con := ?_, fib := ?_, dg := ?_,
      unit_interval_condition := ?_, recursive_weight_step := ?_, gen := ?_, fiber_weight_eq := ?_, integer_weight_condition_1 := ?_ }
  · unfold TranscendentalParameter.transcendental_parameter_condition
    rw [PrimeMass_2.mobius_preserves_ideal_condition]
    exact hη.frobenius_scaling_of_admissible
  · intro s g hg
    rw [TranscendentalParameter.finite_fiber_matrix_action]
    refine hη.fix _ g ?_
    change (fun ω => exists_unique_power_series_lift (v₀ : ZMod (p ^ n)) (prime_power_lift_condition_reindex g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [PrimeMass_2.specialization_pairing_identity]
    exact hη.pos u hu
  · intro B
    rw [PrimeMass_2.specialization_pairing_identity]
    exact hη.neg B
  · rw [PrimeMass_2.integral_sq_mobius]
    exact hη.norm_sq_eq_step_sum
  · intro y hy hg
    rw [PrimeMass_2.depth_weight_mobius_action, PrimeMass_2.fiber_range_sub_eq, ← PrimeMass_2.theta_signed_value_translate S (eq_zero_of_forall_lie_eq_zero y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [TranscendentalParameter.finite_fiber_matrix_action, PrimeMass_2.fiber_range_sub_eq, ← PrimeMass_2.theta_signed_value_translate S (eq_zero_of_forall_lie_eq_zero c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold TranscendentalParameter.coefficient_bound_of_algebraic_independence
    rw [PrimeMass_2.mobius_preserves_ideal_condition]
    exact hη.dg hf
  · intro hf x hx
    rw [PrimeMass_2.depth_weight_mobius_action, PrimeMass_2.residue_action_fixes_infty,
      ← PrimeMass_2.signed_theta_lift S hUT (PrimeMass_2.denominator_growth_sign_order _) int_109 (v₀ : ZMod (p ^ n))]
    exact hη.unit_interval_condition hf x hx
  · intro hf y hy hfy hg
    rw [PrimeMass_2.depth_weight_mobius_action, PrimeMass_2.residue_action_fixes_infty,
      ← PrimeMass_2.signed_theta_lift S (h_loc_6340 y hy) hfy int_109 (v₀ : ZMod (p ^ n))]
    exact hη.recursive_weight_step hf y hy hfy hg
  · intro hf y hy hfy v
    rw [PrimeMass_2.specialization_pairing_identity, PrimeMass_2.lifted_residue_weight S (h_loc_6340 y hy) hfy int_109 v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [TranscendentalParameter.finite_fiber_matrix_action, PrimeMass_2.fiber_range_sub_const, PrimeMass_2.lifted_residue_weight S (h_loc_6340 c hc) hi.1 int_109 v₀ v]
    exact hη.fiber_weight_eq hi _
  · intro hi w y hy hg
    rw [PrimeMass_2.depth_weight_mobius_action, PrimeMass_2.fiber_range_sub_eq, ← PrimeMass_2.theta_signed_value_translate S (eq_zero_of_forall_lie_eq_zero y U) Z v₀ w]
    exact hη.integer_weight_condition_1 hi _ y hy hg

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

