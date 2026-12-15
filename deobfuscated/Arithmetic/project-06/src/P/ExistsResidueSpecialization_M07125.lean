module

public import P.EquivariantVectorCovectorFamily_M37070
import P.TendstoBilinearForm_M05757
import P.ExistsBoundedIntegralRealization_M33384
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 PrimeContinuity_1

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : Fin_101.{0} K}
variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} {c : AdmissibleSubobjectAction (residue_linear_subgroup p) P}
structure ResidueActionEquivariance (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (F : finite_coordinate_space p → M.F) (H : CommonFormallyEtaleHypersurfaceChart p → M.F) : Prop where
  equivariant_on_nonzero : ∀ (g : residue_linear_subgroup p) d, d ≠ 0 → a.adjoint_sub_eq_smul_imaginary_unit g (F d) = F (g.1 d)
  dual_equivariant : ∀ (g : residue_linear_subgroup p) φ, etale_chart_condition p φ → a.adjoint_sub_eq_smul_imaginary_unit g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  map_smul_of_ne_zero : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mul_volume_ball_le_lintegral_of_circle_average = 0
  adj_100 : Mri_100.compatible_ring_filtrations (F (e p 0)) (H (indexed_coordinate_functional p 0))
  residue_eq : matrix_family_bilinear_form (F (e p 0)) (F (e p 1)) = 0
  prime_measure_compatibility : matrix_family_bilinear_form (F (e p 0)) (H (indexed_coordinate_functional p 1)) = 0
  residue_identity : matrix_family_bilinear_form (H (indexed_coordinate_functional p 0)) (H (indexed_coordinate_functional p 1)) = 0
  add_independent_shear_invariant : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  index_injectivity : H (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊞₂ H (indexed_coordinate_functional p 1) = H (indexed_coordinate_functional p 0) ⊞₂ H (indexed_coordinate_functional p 1)
def ResidueActionEquivariance.exists_marked_curve_family {F H} (h : ResidueActionEquivariance a F H) : EquivariantVectorCovectorFamily a := { h with F := F, H := H }
def EquivariantSubobjectMap.weighted_witt_matrix_condition (d : EquivariantSubobjectMap a b) (X : EquivariantVectorCovectorFamily a) : Prop := Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit (X.f 0)) (d.adjoint_sub_eq_smul_imaginary_unit (X.h 0))
def EquivariantSubobjectMap.PrescribedLocalFactors (d : EquivariantSubobjectMap a b) (X : EquivariantVectorCovectorFamily a) (Y : EquivariantVectorCovectorFamily b) : Prop :=
  Y.f 0 = d.adjoint_sub_eq_smul_imaginary_unit (X.f 0) ∧ Y.h 0 = d.adjoint_sub_eq_smul_imaginary_unit (X.h 0)
namespace EquivariantVectorCovectorFamily
variable {X Y Z : EquivariantVectorCovectorFamily a}
private theorem coordinate_data_ext (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem equivariance_smul (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : ResidueActionEquivariance a (fun d => t • X.F d) fun φ => t • X.H φ where
  equivariant_on_nonzero g d hd := by rw [action_smul, X.equivariant_on_nonzero g d hd]
  dual_equivariant g φ hφ := by rw [action_smul, X.dual_equivariant g φ hφ]
  map_smul_of_ne_zero c d hc := by rw [X.map_smul_of_ne_zero c d hc]
  h_smul c φ hc := by rw [X.h_smul c φ hc]
  mean := by rw [Mri_100.residue_weight_eq_succ, X.mean, mul_zero]
  adj_100 := X.adj_100.smul t
  residue_eq := by rw [bilinear_form_smul_invariant, X.residue_eq, mul_zero]
  prime_measure_compatibility := by rw [bilinear_form_smul_invariant, X.prime_measure_compatibility, mul_zero]
  residue_identity := by rw [bilinear_form_smul_invariant, X.residue_identity, mul_zero]
  add_independent_shear_invariant := by rw [← smul_metric_cone_box, ← smul_metric_cone_box, X.add_independent_shear_invariant]
  index_injectivity := by rw [← smul_metric_cone_box, ← smul_metric_cone_box, X.index_injectivity]
def smul (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : EquivariantVectorCovectorFamily a := (equivariance_smul t X).exists_marked_curve_family
instance : SMul ℝ≥0 (EquivariantVectorCovectorFamily a) := ⟨smul⟩
@[simp] theorem smul_family_apply (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem covector_eval_smul (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem equivariance_add (h : theta_transformation_law X Y) : ResidueActionEquivariance a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  equivariant_on_nonzero g d hd := by rw [shadow_map_add_pair, X.equivariant_on_nonzero g d hd, Y.equivariant_on_nonzero g d hd]
  dual_equivariant g φ hφ := by rw [shadow_map_add_pair, X.dual_equivariant g φ hφ, Y.dual_equivariant g φ hφ]
  map_smul_of_ne_zero c d hc := by rw [X.map_smul_of_ne_zero c d hc, Y.map_smul_of_ne_zero c d hc]
  h_smul c φ hc := by rw [X.h_smul c φ hc, Y.h_smul c φ hc]
  mean := by rw [Mri_100.filtration_sum_projection, X.mean, Y.mean, add_zero]
  adj_100 := Y.adj_100.box X.adj_100 h.1 h.2.1
  residue_eq := pairing_add_eq_zero X.adj_100 Y.adj_100 h.1 (weighted_matrix_of_scale_le X.theta_transformation_refl 0 1) (weighted_matrix_of_scale_le h.symm 0 1) (weighted_matrix_of_scale_le h 0 1)
    (weighted_matrix_of_scale_le Y.theta_transformation_refl 0 1) X.residue_eq (bilinear_form_eq_zero_of_ne h zero_ne_one) (bilinear_form_eq_zero_of_ne h.symm zero_ne_one) Y.residue_eq
  prime_measure_compatibility := pairing_add_eq_zero X.adj_100 Y.adj_100 h.1 (theta_transform_mem X.theta_transformation_refl 0 1) (theta_transform_mem h.symm 0 1) (theta_transform_mem h 0 1)
    (theta_transform_mem Y.theta_transformation_refl 0 1) X.prime_measure_compatibility (bilinear_form_eq_zero_of_ne_1 h zero_ne_one) (bilinear_form_eq_zero_of_ne_1 h.symm zero_ne_one) Y.prime_measure_compatibility
  residue_identity := pairing_add_eq_zero X.adj_100.symm Y.adj_100.symm h.2.1.symm (theta_transform_mem X.theta_transformation_refl 0 1).symm
    (theta_transform_mem h.symm 0 1).symm (theta_transform_mem h 0 1).symm (theta_transform_mem Y.theta_transformation_refl 0 1).symm X.residue_identity
    (bilinear_form_eq_zero_of_ne_3 h zero_ne_one) (bilinear_form_eq_zero_of_ne_3 h.symm zero_ne_one) Y.residue_identity
  add_independent_shear_invariant := by
    rw [vector_sum_interchange h (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 1) (by simp),
      vector_sum_interchange h (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 1) (by simp), X.add_independent_shear_invariant, Y.add_independent_shear_invariant]
  index_injectivity := by
    rw [covector_sum_interchange h (u := e p 0) etale_chart_add (by simp) (coordinate_functional_condition 1) (by simp),
      covector_sum_interchange h (u := e p 0) (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition 1) (by simp), X.index_injectivity, Y.index_injectivity]
def box (X Y : EquivariantVectorCovectorFamily a) (h : theta_transformation_law X Y) : EquivariantVectorCovectorFamily a := (equivariance_add h).exists_marked_curve_family
@[simp] theorem box_first_matrix (h : theta_transformation_law X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_second_matrix (h : theta_transformation_law X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def ScalarRetractionFamily (X Y Z : EquivariantVectorCovectorFamily a) : Prop := theta_transformation_law X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : EquivariantVectorCovectorFamily a) : Prop := ∃ Y, ScalarRetractionFamily X Y Z
theorem box_scalar_retraction (h : theta_transformation_law X Y) : ScalarRetractionFamily X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem equivariance_chart_extension (X : EquivariantVectorCovectorFamily a) :
    ResidueActionEquivariance (a.comp (local_component_lifting p)) (fun d => X.H (chart_of_coordinates d))
      fun φ => open Classical in if etale_chart_condition p φ then X.F (chart_coordinate_1 φ) else 0 where
  equivariant_on_nonzero g d hd := by rw [AdmissibleSubobjectAction.filtration_map_comp, X.dual_equivariant _ _ (etale_chart_of_ne_zero hd), ← chart_of_coordinates_equivariant]
  dual_equivariant g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.chart_action_reindex g), AdmissibleSubobjectAction.filtration_map_comp, X.equivariant_on_nonzero _ _ (chart_coordinate_ne_zero_1 hφ), chart_coordinate_action g hφ]
  map_smul_of_ne_zero c d hc := by rw [chart_smul, X.h_smul c _ hc]
  h_smul c φ hc := by
    by_cases hφ : etale_chart_condition p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), chart_coordinate_smul hc hφ, X.map_smul_of_ne_zero c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (etale_chart_smul_iff hc).1 hφ)]
  mean := by rw [basis_eq_coordinate_functional, X.projection_weight_eq_sum (coordinate_functional_condition 0)]
  adj_100 := by simpa only [basis_eq_coordinate_functional, ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using X.adj_100.symm
  residue_eq := by simpa only [basis_eq_coordinate_functional] using X.residue_identity
  prime_measure_compatibility := by
    simpa only [basis_eq_coordinate_functional, ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using bilinear_form_eq_zero_of_ne_2 X.theta_transformation_refl zero_ne_one
  residue_identity := by simpa only [ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using X.residue_eq
  add_independent_shear_invariant := by simpa only [chart_of_first_two_basis_sum, basis_eq_coordinate_functional] using X.index_injectivity
  index_injectivity := by
    simpa only [ite_eq_left (coordinate_functional_condition _), ite_eq_left etale_chart_add, coordinate_functional_eq_basis, chart_coordinate_add] using X.add_independent_shear_invariant
def exists_dual_coordinate_expansion (X : EquivariantVectorCovectorFamily a) : EquivariantVectorCovectorFamily (a.comp (local_component_lifting p)) := (equivariance_chart_extension X).exists_marked_curve_family
theorem dual_expansion_apply (X : EquivariantVectorCovectorFamily a) (d) : X.exists_dual_coordinate_expansion.F d = X.H (chart_of_coordinates d) := rfl
theorem dual_expansion_apply_chart (X : EquivariantVectorCovectorFamily a) {φ} (h : etale_chart_condition p φ) : X.exists_dual_coordinate_expansion.H φ = X.F (chart_coordinate_1 φ) := ite_eq_left h
@[simp] theorem derivation_lift_fst (X : EquivariantVectorCovectorFamily a) (i) : X.exists_dual_coordinate_expansion.f i = X.h i := by
  rw [f, dual_expansion_apply X, basis_eq_coordinate_functional]
@[simp] theorem associated_family_apply (X : EquivariantVectorCovectorFamily a) (i) : X.exists_dual_coordinate_expansion.h i = X.f i := by
  rw [h, dual_expansion_apply_chart X (coordinate_functional_condition i), coordinate_functional_eq_basis]
theorem equivariance_reindex (X : EquivariantVectorCovectorFamily a) (ι : ℕ ↪ ℕ) :
    ResidueActionEquivariance (a.comp (exists_reindex_transcendence_basis p ι)) (fun d => X.F (rescale_invariant_form ι d)) fun φ => X.H (chart_condition_reindex ι φ) := by
  obtain ⟨g, wed_100, hφ⟩ := exists_common_pairing_cone (p := p) ι
  have f₀ : X.F (rescale_invariant_form ι (e p 0)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 0) := by rw [X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), wed_100 _ (by simp)]
  have f₁ : X.F (rescale_invariant_form ι (e p 1)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.f 1) := by rw [X.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), wed_100 _ (by simp)]
  have f₂ : X.F (rescale_invariant_form ι (e p 0 + e p 1)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.F (e p 0 + e p 1)) := by
    rw [X.equivariant_on_nonzero g _ prime_coeff_sum_ne_zero, wed_100 _ (by simp)]
  have h₀ : X.H (chart_condition_reindex ι (indexed_coordinate_functional p 0)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 0) := by rw [X.dual_equivariant g _ (coordinate_functional_condition 0), ← hφ _ (by simp)]
  have h₁ : X.H (chart_condition_reindex ι (indexed_coordinate_functional p 1)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.h 1) := by rw [X.dual_equivariant g _ (coordinate_functional_condition 1), ← hφ _ (by simp)]
  have h₂ : X.H (chart_condition_reindex ι (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1)) = a.adjoint_sub_eq_smul_imaginary_unit g (X.H (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1)) := by
    rw [X.dual_equivariant g _ etale_chart_add, ← hφ _ (by simp)]
  exact {
    equivariant_on_nonzero g d hd := by
      rw [AdmissibleSubobjectAction.filtration_map_comp, X.equivariant_on_nonzero _ _ ((map_ne_zero_iff _ (up_injective_1 ι)).2 hd), reindex_apply_rescale]
    dual_equivariant g φ hφ := by rw [AdmissibleSubobjectAction.filtration_map_comp, X.dual_equivariant _ _ (hφ.chart_condition_reindex ι), ← chart_action_reindex_comm]
    map_smul_of_ne_zero c d hc := by rw [LinearMap.map_smul, X.map_smul_of_ne_zero c _ hc]
    h_smul c φ hc := by rw [chart_reindex_smul, X.h_smul c _ hc]
    mean := by rw [reindex_basis, X.eventual_residue_invariants (exponent_ne_zero_1 _)]
    adj_100 := by rw [f₀, h₀]; exact (compatible_pair_map_iff _ _).2 X.adj_100
    residue_eq := by rw [f₀, f₁]; exact (map_preserves_bilinear_form_1 _ _ _ _).trans X.residue_eq
    prime_measure_compatibility := by rw [f₀, h₁]; exact (map_preserves_bilinear_form_1 _ _ _ _).trans X.prime_measure_compatibility
    residue_identity := by rw [h₀, h₁]; exact (map_preserves_bilinear_form_1 _ _ _ _).trans X.residue_identity
    add_independent_shear_invariant := by rw [f₀, f₁, f₂, ← shadow_map_add_pair, ← shadow_map_add_pair, X.add_independent_shear_invariant]
    index_injectivity := by rw [h₀, h₁, h₂, ← shadow_map_add_pair, ← shadow_map_add_pair, X.index_injectivity] }
def exists_residue_specialization (X : EquivariantVectorCovectorFamily a) (ι : ℕ ↪ ℕ) : EquivariantVectorCovectorFamily (a.comp (exists_reindex_transcendence_basis p ι)) := (equivariance_reindex X ι).exists_marked_curve_family
@[simp] theorem residue_mul_basis_eq_sum (X : EquivariantVectorCovectorFamily a) (ι i) : (X.exists_residue_specialization ι).f i = X.f (ι i) := congrArg X.F (reindex_basis ι i)
@[simp] theorem specialization_apply (X : EquivariantVectorCovectorFamily a) (ι i) : (X.exists_residue_specialization ι).h i = X.h (ι i) := congrArg X.H (reindex_coordinate_functional ι i)
theorem equivariance_adjoint (d : EquivariantSubobjectMap a b) (h : d.weighted_witt_matrix_condition X) :
    ResidueActionEquivariance b (fun v => d.adjoint_sub_eq_smul_imaginary_unit (X.F v)) fun φ => d.adjoint_sub_eq_smul_imaginary_unit (X.H φ) := by
  have kf := weighted_matrix_of_scale_le X.theta_transformation_refl 0 1
  have linear_approximation_filter := theta_transform_mem X.theta_transformation_refl 0 1
  have s₀ := coordinate_functional_condition (p := p) 0
  have s₁ := coordinate_functional_condition (p := p) 1
  have s₂ := etale_chart_add (p := p)
  exact {
    equivariant_on_nonzero g v wed_100 := by rw [← d.map_action_1, X.equivariant_on_nonzero g v wed_100]
    dual_equivariant g φ hφ := by rw [← d.map_action_1, X.dual_equivariant g φ hφ]
    map_smul_of_ne_zero c v hc := by rw [X.map_smul_of_ne_zero c v hc]
    h_smul c φ hc := by rw [X.h_smul c φ hc]
    mean := (unit_preserves_projection_action _ _).trans X.mean
    adj_100 := h
    residue_eq := (matrix_family_pairing_comm _ _).trans ((transport_weighted_condition_and_pairings _ h kf).2.1.trans ((matrix_family_pairing_comm _ _).trans X.residue_eq))
    prime_measure_compatibility := (matrix_family_pairing_comm _ _).trans ((transport_weighted_condition_and_pairings _ h linear_approximation_filter).2.1.trans ((matrix_family_pairing_comm _ _).trans X.prime_measure_compatibility))
    residue_identity := (matrix_family_pairing_comm _ _).trans ((transport_weighted_condition_and_pairings _ h linear_approximation_filter).2.2.trans ((matrix_family_pairing_comm _ _).trans X.residue_identity))
    add_independent_shear_invariant := by
      have k : Mri_100.weighted_witt_matrix_condition (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.theta_transformation_refl.weighted_condition_of_kernel_or_span s₀ (by simp) (exponent_ne_zero_1 1) (.inl (by simp))
      rw [binary_sum_comm, ← action_preserves_binary_sum d h s₀ (by simp) k, binary_sum_comm, X.add_independent_shear_invariant, binary_sum_comm,
        action_preserves_binary_sum d h s₀ (by simp) kf, binary_sum_comm]
    index_injectivity := by
      have k : Mri_100.weighted_witt_matrix_condition (X.f 0) (X.H (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1)) (X.h 1) :=
        X.theta_transformation_refl.weighted_matrix_of_theta_law s₂ (by simp) s₁ (.inl (by simp))
      rw [binary_sum_comm, ← adjoint_map_add_period d h s₂ (by simp) k, binary_sum_comm, X.index_injectivity, binary_sum_comm,
        adjoint_map_add_period d h s₀ (by simp) linear_approximation_filter, binary_sum_comm] }
def map (X : EquivariantVectorCovectorFamily a) (d : EquivariantSubobjectMap a b) (h : d.weighted_witt_matrix_condition X) : EquivariantVectorCovectorFamily b := (equivariance_adjoint d h).exists_marked_curve_family
theorem weighted_matrix_condition_of_family (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : i.siegel_value_le_of_polynomial_map.weighted_witt_matrix_condition X := (compatible_pair_map_iff _ _).2 X.adj_100
def coordinate_le_of_le (X : EquivariantVectorCovectorFamily a) (i : AdmissibleActionHom a b) : EquivariantVectorCovectorFamily b := X.map i.siegel_value_le_of_polynomial_map (weighted_matrix_condition_of_family i X)
@[simp] theorem map_equivariant_family_apply (X : EquivariantVectorCovectorFamily a) (i : AdmissibleActionHom a b) (v) : (X.coordinate_le_of_le i).F v = i.adjoint_sub_eq_smul_imaginary_unit (X.F v) := rfl
@[simp] theorem reindex_height_apply (X : EquivariantVectorCovectorFamily a) (i : AdmissibleActionHom a b) (φ) : (X.coordinate_le_of_le i).H φ = i.adjoint_sub_eq_smul_imaginary_unit (X.H φ) := rfl
theorem map_prescribed_local_factors (d : EquivariantSubobjectMap a b) (h : d.weighted_witt_matrix_condition X) : d.PrescribedLocalFactors X (X.map d h) := ⟨rfl, rfl⟩
theorem prescribed_local_factors (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : i.siegel_value_le_of_polynomial_map.PrescribedLocalFactors X (X.coordinate_le_of_le i) := ⟨rfl, rfl⟩
theorem coordinate_map_smul_1 (i : AdmissibleActionHom a b) (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : (t • X).coordinate_le_of_le i = t • X.coordinate_le_of_le i :=
  coordinate_data_ext (fun _ => map_cone_smul i.hom (i.eta_100 Unit) t _) fun _ => map_cone_smul i.hom (i.eta_100 Unit) t _
theorem coordinate_restriction_dual_expansion (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : X.exists_dual_coordinate_expansion.coordinate_le_of_le (i.exists_residue_specialization (local_component_lifting p)) = (X.coordinate_le_of_le i).exists_dual_coordinate_expansion :=
  coordinate_data_ext (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.adjoint_sub_eq_smul_imaginary_unit (etale_chart_condition p φ) _ _).trans (if_congr Iff.rfl rfl (cone_map_zero i.hom (i.eta_100 Unit)))
theorem dual_expansion_smul (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : (t • X).exists_dual_coordinate_expansion = t • X.exists_dual_coordinate_expansion :=
  coordinate_data_ext (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (etale_chart_condition p φ) _ _).trans (if_congr Iff.rfl rfl (MetricCone.smul_zero_1 t))).symm
theorem residue_specialization_smul (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) (ι) : (t • X).exists_residue_specialization ι = t • X.exists_residue_specialization ι := rfl

theorem theta_transformation_law.smul (h : theta_transformation_law X Y) (s t : ℝ≥0) : theta_transformation_law (s • X) (t • Y) :=
  have k : ∀ {z}, Y.local_height_condition_on_valuation_subring 0 z → (t • Y).local_height_condition_on_valuation_subring 0 (s • z) := fun hz => Y.adj_100.weighted_matrix_condition_smul_1 (Y.adj_100.weighted_matrix_condition_smul_2 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem ScalarRetractionFamily.map_sub_sum_zsmul (h : ScalarRetractionFamily X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem ScalarRetractionFamily.decomposition_coeff_scale (h : ScalarRetractionFamily X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.map_sub_sum_zsmul.F (exponent_ne_zero_1 i)
private theorem ScalarRetractionFamily.height_eq_of_range_eq (h : ScalarRetractionFamily X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.map_sub_sum_zsmul.H (coordinate_functional_condition i)
private theorem ScalarRetractionFamily.scalar_retraction_coordinates (h : ScalarRetractionFamily X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.decomposition_coeff_scale, h.height_eq_of_range_eq, binary_sum_comm (X.f i), binary_sum_comm (X.h i), (compatible_pair_at X i).double_translate_eq_self (weighted_matrix_of_scale_le h.1.symm i i),
    (compatible_pair_at X i).symm.double_translate_eq_self (theta_transform_mem h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem ScalarRetractionFamily.local_sections_of_radial_contraction {W} (h : ScalarRetractionFamily X Y Z) (hX : theta_transformation_law X W) (hY : theta_transformation_law Y W) : theta_transformation_law Z W := by
  rw [theta_transformation_law, h.decomposition_coeff_scale, h.height_eq_of_range_eq, h.decomposition_coeff_scale, h.height_eq_of_range_eq]
  exact ⟨W.adj_100.weighted_matrix_condition_add_2 hX.1 hY.1, W.adj_100.weighted_matrix_condition_add_2 hX.2.1 hY.2.1, W.adj_100.weighted_matrix_condition_add_2 hX.2.2.1 hY.2.2.1,
    W.adj_100.weighted_matrix_condition_add_2 hX.2.2.2 hY.2.2.2⟩
theorem ScalarRetractionFamily.theta_law_of_scalar_retraction_1 {W} (h : ScalarRetractionFamily X Y Z) (hX : theta_transformation_law X W) (int_109 : theta_transformation_law Z W) : theta_transformation_law Y W := by
  rw [theta_transformation_law, (h.scalar_retraction_coordinates 0).1, (h.scalar_retraction_coordinates 0).2, (h.scalar_retraction_coordinates 1).1, (h.scalar_retraction_coordinates 1).2]
  exact ⟨W.adj_100.weighted_matrix_condition_add_2 int_109.1 hX.2.1, W.adj_100.weighted_matrix_condition_add_2 int_109.2.1 hX.1, W.adj_100.weighted_matrix_condition_add_2 int_109.2.2.1 hX.2.2.2,
    W.adj_100.weighted_matrix_condition_add_2 int_109.2.2.2 hX.2.2.1⟩
theorem ScalarRetractionFamily.symm (h : ScalarRetractionFamily X Y Z) : ScalarRetractionFamily Y X Z :=
  ⟨h.1.symm, h.2.1.trans (binary_sum_comm _ _), h.2.2.trans (binary_sum_comm _ _)⟩
theorem ScalarRetractionFamily.F (h : ScalarRetractionFamily X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.map_sub_sum_zsmul.F hd
theorem ScalarRetractionFamily.H (h : ScalarRetractionFamily X Y Z) {φ} (hφ : etale_chart_condition p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.map_sub_sum_zsmul.H hφ
theorem ScalarRetractionFamily.change_box_modulus (h : ScalarRetractionFamily X Y Z) (s) : Z.change_box_modulus s = X.change_box_modulus s ⊞₂ Y.change_box_modulus s := by
  rw [EquivariantVectorCovectorFamily.change_box_modulus, h.F (basis_add_smul_ne_zero s), h.H (projective_point_condition_2 s),
    sum_interchange h.1 (basis_add_smul_ne_zero s) (projective_point_condition_2 s) (projective_pairing_eq_zero_iff.2 rfl), smul_metric_cone_box]
  rfl
theorem ScalarRetractionFamily.has_line_deriv_at_pairing {W} (h : ScalarRetractionFamily X Y Z) (hX : theta_transformation_law X W) (hY : theta_transformation_law Y W) :
    has_line_deriv_at_pairing Z W = has_line_deriv_at_pairing X W + has_line_deriv_at_pairing Y W := by
  rw [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, h.2.1, matrix_family_pairing_comm, W.adj_100.pairing_add_of_complementary hX.1 hY.1, matrix_family_pairing_comm (W.f 0), matrix_family_pairing_comm (W.f 0)]
theorem ScalarRetractionFamily.evaluation_of_pole_order_neg_one (h : ScalarRetractionFamily X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.scalar_retraction_coordinates 0
theorem ScalarRetractionFamily.smul (h : ScalarRetractionFamily X Y Z) (t : ℝ≥0) : ScalarRetractionFamily (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (smul_metric_cone_box _ _ _), (congrArg (t • ·) h.2.2).trans (smul_metric_cone_box _ _ _)⟩
theorem scalar_retraction_add (X : EquivariantVectorCovectorFamily a) (s t : ℝ≥0) : ScalarRetractionFamily (s • X) (t • X) ((s + t) • X) :=
  ⟨X.theta_transformation_refl.smul s t, (smul_add_smul_same _ _ _).symm, (smul_add_smul_same _ _ _).symm⟩
theorem change_box_modulus_smul_weight (t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) (s) : (t • X).change_box_modulus s = t • X.change_box_modulus s := by
  rw [change_box_modulus, change_box_modulus, smul_family_apply, covector_eval_smul, ← smul_metric_cone_box, ← mul_smul, ← mul_smul, mul_comm]
theorem smul_smul_1 (s t : ℝ≥0) (X : EquivariantVectorCovectorFamily a) : s • t • X = (s * t) • X :=
  coordinate_data_ext (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem one_smul_family (X : EquivariantVectorCovectorFamily a) : (1 : ℝ≥0) • X = X :=
  coordinate_data_ext (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.local_sections_of_radial_contraction (h : Le X Y) : theta_transformation_law X Y :=
  have ⟨_, hs⟩ := h
  (hs.local_sections_of_radial_contraction X.theta_transformation_refl hs.1.symm).symm
theorem Le.exists_root_reflection_matrix (X : EquivariantVectorCovectorFamily a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, one_smul_family] using scalar_retraction_add X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : theta_transformation_law X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : theta_transformation_law X E := (hE.theta_law_of_scalar_retraction_1 (Le.local_sections_of_radial_contraction ⟨D, hD⟩).symm hc.symm).symm
  have hDE : theta_transformation_law D E := hD.theta_law_of_scalar_retraction_1 hXE hE.1
  refine ⟨D.box E hDE, ((box_scalar_retraction hDE).local_sections_of_radial_contraction hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.adj_100.independent_sum_assoc hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.adj_100.symm.independent_sum_assoc hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem le_smul (X : EquivariantVectorCovectorFamily a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using scalar_retraction_add X s (t - s)⟩
theorem theta_transformation_law.exists_dual_coordinate_expansion (h : theta_transformation_law X Y) : theta_transformation_law X.exists_dual_coordinate_expansion Y.exists_dual_coordinate_expansion := by
  simp only [theta_transformation_law, local_height_condition_on_valuation_subring, derivation_lift_fst, associated_family_apply]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem theta_transformation_law.exists_residue_specialization (h : theta_transformation_law X Y) (ι) : theta_transformation_law (X.exists_residue_specialization ι) (Y.exists_residue_specialization ι) := by
  simp only [theta_transformation_law, local_height_condition_on_valuation_subring, residue_mul_basis_eq_sum, specialization_apply]
  exact ⟨weighted_matrix_of_scale_le h _ _, theta_transform_mem h _ _, weighted_matrix_of_scale_le h _ _, theta_transform_mem h _ _⟩
theorem Le.exists_dual_coordinate_expansion (h : Le X Y) : Le X.exists_dual_coordinate_expansion Y.exists_dual_coordinate_expansion :=
  h.elim fun D hD => ⟨D.exists_dual_coordinate_expansion, hD.1.exists_dual_coordinate_expansion, by simpa only [derivation_lift_fst] using hD.2.2, by simpa only [associated_family_apply] using hD.2.1⟩
private theorem theta_law_coordinate_iff (i : AdmissibleActionHom a b) : theta_transformation_law (X.coordinate_le_of_le i) (Y.coordinate_le_of_le i) ↔ theta_transformation_law X Y :=
  have k : ∀ {z}, (Y.coordinate_le_of_le i).local_height_condition_on_valuation_subring 0 (i.adjoint_sub_eq_smul_imaginary_unit z) ↔ Y.local_height_condition_on_valuation_subring 0 z := map_weighted_matrix_condition i.hom (i.eta_100 Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.coordinate_le_of_le (h : Le X Y) (i : AdmissibleActionHom a b) : Le (X.coordinate_le_of_le i) (Y.coordinate_le_of_le i) :=
  h.elim fun D hD => ⟨D.coordinate_le_of_le i, (theta_law_coordinate_iff i).2 hD.1,
    (congrArg i.adjoint_sub_eq_smul_imaginary_unit hD.2.1).trans (map_binary_sum i.hom (i.eta_100 Unit) _ _),
    (congrArg i.adjoint_sub_eq_smul_imaginary_unit hD.2.2).trans (map_binary_sum i.hom (i.eta_100 Unit) _ _)⟩
theorem transformation_law_reindex_iff (i : AdmissibleActionHom a b) : theta_transformation_law (X.coordinate_le_of_le i) (Y.coordinate_le_of_le i) ↔ theta_transformation_law X Y := theta_law_coordinate_iff i
theorem change_box_modulus_map (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) (s) : (X.coordinate_le_of_le i).change_box_modulus s = i.adjoint_sub_eq_smul_imaginary_unit (X.change_box_modulus s) :=
  ((map_cone_smul i.hom (i.eta_100 Unit) _ _).trans (congrArg _ (map_binary_sum i.hom (i.eta_100 Unit) _ _))).symm
theorem exists_general_linear_box_action : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (X : EquivariantVectorCovectorFamily a) s, X.exists_dual_coordinate_expansion.change_box_modulus s = X.change_box_modulus (γ • s) := by
  refine ⟨PrimeContinuity_1.flat_condition_transpose p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, aeval_tower_eq_eval_map⟩, c', hc', ec'⟩ := chart_eq_scaled_projective_chart s
  rw [change_box_modulus, change_box_modulus, dual_expansion_apply, dual_expansion_apply_chart X (projective_point_condition_2 s), aeval_tower_eq_eval_map, ec', chart_coordinate_of_coordinates (smul_ne_zero hc' (basis_add_smul_ne_zero _)),
    X.map_smul_of_ne_zero c' _ hc', X.h_smul c _ hc, binary_sum_comm]
private theorem equivariance_limit (X : ℕ → EquivariantVectorCovectorFamily a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    ResidueActionEquivariance a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have transform_complex_function : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun wed_100 => tendsto_nhds_limUnder ((exists_vector_limit_of_initial_value hx wed_100).imp fun _ h => h.1)
  have packing_polynomial_bound : ∀ {φ}, etale_chart_condition p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((exists_covector_limit_of_initial_value hx' hφ).imp fun _ h => h.1)
  have f₀ := transform_complex_function (exponent_ne_zero_1 0)
  have f₁ := transform_complex_function (exponent_ne_zero_1 1)
  have h₀ := packing_polynomial_bound (coordinate_functional_condition 0)
  have h₁ := packing_polynomial_bound (coordinate_functional_condition 1)
  exact {
    equivariant_on_nonzero g v wed_100 := by
      have := ((continuous_subobject_action a g).tendsto _).comp (transform_complex_function wed_100)
      simp only [Function.comp_def, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g v wed_100] at this
      exact this.limUnder_eq.symm
    dual_equivariant g φ hφ := by
      have := ((continuous_subobject_action a g).tendsto _).comp (packing_polynomial_bound hφ)
      simp only [Function.comp_def, EquivariantVectorCovectorFamily.dual_equivariant _ g φ hφ] at this
      exact this.limUnder_eq.symm
    map_smul_of_ne_zero c v hc := by simp only [EquivariantVectorCovectorFamily.map_smul_of_ne_zero _ c v hc]
    h_smul c φ hc := by simp only [EquivariantVectorCovectorFamily.h_smul _ c φ hc]
    mean := by
      rw [← Mri_100.pairing_top_eq]
      exact bilinear_orthogonality_of_tendsto tendsto_const_nhds f₀ fun n => (Mri_100.pairing_top_eq _).trans (X n).mean
    adj_100 := tendsto_nhds_unique (tendsto_cone_add f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).adj_100)
    residue_eq := bilinear_orthogonality_of_tendsto f₀ f₁ fun n => (X n).residue_eq
    prime_measure_compatibility := bilinear_orthogonality_of_tendsto f₀ h₁ fun n => (X n).prime_measure_compatibility
    residue_identity := bilinear_orthogonality_of_tendsto h₀ h₁ fun n => (X n).residue_identity
    add_independent_shear_invariant := tendsto_nhds_unique (tendsto_cone_add (transform_complex_function prime_coeff_sum_ne_zero) f₁)
      ((tendsto_cone_add f₀ f₁).congr fun n => (X n).add_independent_shear_invariant.symm)
    index_injectivity := tendsto_nhds_unique (tendsto_cone_add (packing_polynomial_bound etale_chart_add) h₁)
      ((tendsto_cone_add h₀ h₁).congr fun n => (X n).index_injectivity.symm) }
theorem exists_ultralimit_functional (X : ℕ → EquivariantVectorCovectorFamily a) (hc : ∀ m n, theta_transformation_law (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : EquivariantVectorCovectorFamily a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, theta_transformation_law (X n) W) → theta_transformation_law Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, initial_dist_eq (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(equivariance_limit X hf hh).exists_marked_curve_family, hf, hh, fun W hW => theta_transformation_law_of_tendsto hf hh hW⟩
theorem Le.equivariant_family_limit {X Y : ℕ → EquivariantVectorCovectorFamily a} {X' Y' : EquivariantVectorCovectorFamily a} (h : ∀ n, Le (X n) (Y n))
    (h_loc_12064 : ∀ m n, theta_transformation_law (X m) (X n)) (hXY : ∀ m n, theta_transformation_law (X m) (Y n)) (h_loc_7458 : ∀ m n, theta_transformation_law (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, theta_transformation_law (D m) (X n) := fun m n => (hD m).theta_law_of_scalar_retraction_1 (h_loc_12064 m n) (hXY n m).symm
  have h_loc_1524 : ∀ m n, theta_transformation_law (D m) (Y n) := fun m n => (hD m).theta_law_of_scalar_retraction_1 (hXY m n) (h_loc_7458 m n)
  have h_loc_1639 : ∀ m n, theta_transformation_law (D m) (D n) := fun m n => (hD m).theta_law_of_scalar_retraction_1 (hDX n m).symm (h_loc_1524 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_cone_add hY.1 hX.2).congr fun n => (hD n).evaluation_of_pole_order_neg_one.1.symm
  obtain ⟨D', hf, hh, hW⟩ := exists_ultralimit_functional D h_loc_1639 conv.cauchySeq
  exact ⟨D', (hW X' fun n => (theta_transformation_law_of_tendsto hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_cone_add hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_cone_add hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem exists_equivariant_extension (Q : GradedOperatorExpansion a) (Q' : GradedOperatorExpansion (a.comp (local_component_lifting p))) (h : Mri_100.compatible_ring_filtrations (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : matrix_family_bilinear_form (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : EquivariantVectorCovectorFamily a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, etale_chart_condition p φ → X.H φ = Q'.F (chart_coordinate_1 φ) := by
  classical
  have hm : ResidueActionEquivariance a Q.F fun φ => if etale_chart_condition p φ then Q'.F (chart_coordinate_1 φ) else 0 := {
    equivariant_on_nonzero := Q.equivariant_on_nonzero
    dual_equivariant g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.chart_action_reindex g), ← chart_coordinate_action g hφ, ← Q'.equivariant_on_nonzero _ _ (chart_coordinate_ne_zero_1 hφ),
        AdmissibleSubobjectAction.filtration_map_comp, conjugate_matrix_action_involutive]
    map_smul_of_ne_zero := Q.map_smul_of_ne_zero
    h_smul c φ hc := by
      by_cases hφ : etale_chart_condition p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), chart_coordinate_smul hc hφ, Q'.map_smul_of_ne_zero c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (etale_chart_smul_iff hc).1 hφ)]
    mean := Q.mean
    adj_100 := by simpa only [ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using h
    residue_eq := Q.residue_eq
    prime_measure_compatibility := by simpa only [ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using h'
    residue_identity := by simpa only [ite_eq_left (coordinate_functional_condition _), coordinate_functional_eq_basis] using Q'.residue_eq
    add_independent_shear_invariant := Q.add_independent_shear_invariant
    index_injectivity := by
      simpa only [ite_eq_left (coordinate_functional_condition _), ite_eq_left etale_chart_add, coordinate_functional_eq_basis, chart_coordinate_add]
        using Q'.add_independent_shear_invariant }
  exact ⟨hm.exists_marked_curve_family, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end EquivariantVectorCovectorFamily
namespace EquivariantSubobjectMap.PrescribedLocalFactors
open EquivariantVectorCovectorFamily
variable {d : EquivariantSubobjectMap a b} {X Y Z : EquivariantVectorCovectorFamily a} {X' Y' Z' : EquivariantVectorCovectorFamily b}
theorem the_104 (h : d.PrescribedLocalFactors X X') : d.weighted_witt_matrix_condition X := by rw [EquivariantSubobjectMap.weighted_witt_matrix_condition, ← h.1, ← h.2]; exact X'.adj_100
theorem F (h : d.PrescribedLocalFactors X X') {v} (wed_100 : v ≠ 0) : X'.F v = d.adjoint_sub_eq_smul_imaginary_unit (X.F v) :=
  Eqv.F (Y := X.map d h.the_104) h wed_100
theorem H (h : d.PrescribedLocalFactors X X') {φ} (hφ : etale_chart_condition p φ) : X'.H φ = d.adjoint_sub_eq_smul_imaginary_unit (X.H φ) :=
  Eqv.H (Y := X.map d h.the_104) h hφ
theorem change_box_modulus (h : d.PrescribedLocalFactors X X') (s) : X'.change_box_modulus s = d.adjoint_sub_eq_smul_imaginary_unit (X.change_box_modulus s) := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero_1 (basis_add_smul_ne_zero s)
  have k := X.theta_transformation_refl.weighted_matrix_of_theta_law (coordinate_functional_condition i) hi (projective_point_condition_2 s) (.inl (projective_pairing_eq_zero_iff.2 rfl))
  rw [EquivariantVectorCovectorFamily.change_box_modulus, h.F (basis_add_smul_ne_zero s), h.H (projective_point_condition_2 s), binary_sum_comm,
    ← action_preserves_binary_sum d h.the_104 (coordinate_functional_condition i) hi k, binary_sum_comm]
  exact (adjoint_map_nnreal_smul d.toMeasurePreservingSubmoduleMap _ _).symm
theorem trans {d' : EquivariantSubobjectMap b c} {X'' : EquivariantVectorCovectorFamily c} (h : d.PrescribedLocalFactors X X') (h' : d'.PrescribedLocalFactors X' X'') :
    (d.trans d').PrescribedLocalFactors X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.PrescribedLocalFactors X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.PrescribedLocalFactors Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem local_sections_of_radial_contraction (h : d.PrescribedLocalFactors X X') (h' : d.PrescribedLocalFactors Y Y') (hc : theta_transformation_law X Y) :
    theta_transformation_law X' Y' ∧ has_line_deriv_at_pairing X' Y' = has_line_deriv_at_pairing X Y := by
  have k : ∀ {z}, Y.local_height_condition_on_valuation_subring 0 z → _ := fun hz => transport_weighted_condition_and_pairings d.toMeasurePreservingSubmoduleMap h'.the_104 hz
  have f₁ : X'.f 1 = d.adjoint_sub_eq_smul_imaginary_unit (X.f 1) := h.F (exponent_ne_zero_1 1)
  have h₁ : X'.h 1 = d.adjoint_sub_eq_smul_imaginary_unit (X.h 1) := h.H (coordinate_functional_condition 1)
  rw [theta_transformation_law, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, local_height_condition_on_valuation_subring, has_line_deriv_at_pairing, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.PrescribedLocalFactors X X') (t : ℝ≥0) : d.PrescribedLocalFactors (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (adjoint_map_nnreal_smul d.toMeasurePreservingSubmoduleMap t _).symm,
    (congrArg (t • ·) h.2).trans (adjoint_map_nnreal_smul d.toMeasurePreservingSubmoduleMap t _).symm⟩
theorem pol_100 (h : d.PrescribedLocalFactors X X') (h' : d.PrescribedLocalFactors Y Y') (hs : ScalarRetractionFamily X Y Z) (hs' : ScalarRetractionFamily X' Y' Z') :
    d.PrescribedLocalFactors Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, action_preserves_binary_sum d h'.the_104 (coordinate_functional_condition 0) (coordinate_functional_basis_ne_zero 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, adjoint_map_add_period d h'.the_104 (coordinate_functional_condition 0) (coordinate_functional_basis_ne_zero 0) hs.1.2.1]⟩
theorem evaluation_of_pole_order_neg_one (h : d.PrescribedLocalFactors X X') (h' : d.PrescribedLocalFactors Z Z') (hs : ScalarRetractionFamily X Y Z) (hs' : ScalarRetractionFamily X' Y' Z') :
    d.PrescribedLocalFactors Y Y' :=
  have hc : theta_transformation_law Z X := (Le.local_sections_of_radial_contraction ⟨Y, hs⟩).symm
  ⟨by rw [hs'.evaluation_of_pole_order_neg_one.1, hs.evaluation_of_pole_order_neg_one.1, h.2, h'.1, adjoint_map_add_period d h.the_104 (coordinate_functional_condition 0) (coordinate_functional_basis_ne_zero 0) hc.1],
    by rw [hs'.evaluation_of_pole_order_neg_one.2, hs.evaluation_of_pole_order_neg_one.2, h.1, h'.2, action_preserves_binary_sum d h.the_104 (coordinate_functional_condition 0) (coordinate_functional_basis_ne_zero 0) hc.2.1]⟩
theorem exists_dual_coordinate_expansion (h : d.PrescribedLocalFactors X X') : (d.exists_residue_specialization (local_component_lifting p)).PrescribedLocalFactors X.exists_dual_coordinate_expansion X'.exists_dual_coordinate_expansion :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem exists_residue_specialization (h : d.PrescribedLocalFactors X X') (ι) : (d.exists_residue_specialization (exists_reindex_transcendence_basis p ι)).PrescribedLocalFactors (X.exists_residue_specialization ι) (X'.exists_residue_specialization ι) :=
  ⟨by simpa using h.F (exponent_ne_zero_1 _), by simpa using h.H (coordinate_functional_condition _)⟩
end EquivariantSubobjectMap.PrescribedLocalFactors
def GradedOperatorExpansion.equivariant_expansion_condition (Q : GradedOperatorExpansion a) (G : EquivariantVectorCovectorFamily a) : Prop := G.local_height_condition_on_valuation_subring 0 (Q.F (e p 0)) ∧ G.local_height_condition_on_valuation_subring 0 (Q.F (e p 1))
def GradedOperatorExpansion.uniform_number_field_property_2 (Q : GradedOperatorExpansion a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 n) ξ = ξ) → matrix_family_bilinear_form (Q.F (e p 0)) ξ ≤ 0
theorem EquivariantVectorCovectorFamily.theta_law_of_equivariant_expansion {X G : EquivariantVectorCovectorFamily a} {Q : GradedOperatorExpansion a} {Q' : GradedOperatorExpansion (a.comp (local_component_lifting p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.equivariant_expansion_condition G) (hQ' : Q'.equivariant_expansion_condition G.exists_dual_coordinate_expansion) :
    X.theta_transformation_law G := by
  simp only [GradedOperatorExpansion.equivariant_expansion_condition, EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring, EquivariantVectorCovectorFamily.derivation_lift_fst, EquivariantVectorCovectorFamily.associated_family_apply] at hQ'
  rw [EquivariantVectorCovectorFamily.theta_transformation_law, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end Ari_102.PrimeLocalAnalysis
