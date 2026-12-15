module

public import P.ExistsDualCoordinateExpansion_M56694
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X Y Z : EquivariantVectorCovectorFamily a}

theorem half_scale_of_theta_transformation (h : theta_transformation_law Z X) (s) : HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.change_box_modulus s) :=
  (X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (h.weighted_conditions_of_theta_law s).1).bilinear_rat_smul_left _
theorem half_scale_elimination_data (h : theta_transformation_law Z X) : HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.weighted_conditions_of_theta_law (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.weighted_conditions_of_theta_law OnePoint.infty
  rw [projective_line_vector_zero] at f₀
  rw [projective_value_zero] at h₁
  exact ⟨((X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (X.compatible_vector_covector_pair.weighted_matrix_condition_add_2 f₀ f₁)).bilinear_rat_smul_left _).smul _,
    ((X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (X.compatible_vector_covector_pair.weighted_matrix_condition_add_2 h₀ h₁)).bilinear_rat_smul_left _).smul _⟩

def equivariant_pairing (Z X : EquivariantVectorCovectorFamily a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem change_box_modulus_sum (h : theta_transformation_law Z X) (s t) :
    Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t) = (Z.change_box_modulus s ⊞₂ X.change_box_modulus t) ⊞₂ equivariant_pairing Z X := by
  rw [← (Z.change_box_add_half s).1, ← (X.change_box_add_half t).2]
  exact HomogeneousEliminationData.partial_add_interchange (Z.compatible_vector_covector_pair.smul _) (X.compatible_vector_covector_pair.smul _).symm (half_scale_of_theta_transformation Z.theta_transformation_refl s) (half_scale_of_theta_transformation h.symm t)
    (half_scale_of_theta_transformation h s).symm (half_scale_of_theta_transformation X.theta_transformation_refl t).symm (half_scale_elimination_data h).1.symm

theorem projective_pair_sum_eq_double (h : theta_transformation_law Z X) {s t} (hst : s ≠ t) :
    (Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t)) ⊞₂ (Z.F (projective_line_vector_1 t) ⊞₂ X.H (projective_functional s)) = equivariant_pairing Z X ⊞₂ equivariant_pairing Z X := by
  obtain ⟨adj_100, par⟩ := orthogonal_sum_compatibility (X.compatible_vector_covector_pair.smul (1 / 2)).symm (Z.compatible_vector_covector_pair.smul (1 / 2)) (half_scale_elimination_data h).1.symm
    (half_scale_elimination_data h).2.symm
  have local_derivation_defect_le := fun s t => HomogeneousEliminationData.box adj_100 (par _ (half_scale_of_theta_transformation h s).symm (half_scale_of_theta_transformation Z.theta_transformation_refl s))
    (par _ (half_scale_of_theta_transformation X.theta_transformation_refl t).symm (half_scale_of_theta_transformation h.symm t))
  have zero := (orthogonal_sum_compatibility (X.compatible_pair_of_ne_1 hst.symm) (Z.compatible_pair_of_ne_1 hst) (elimination_of_distinct_parameters h hst).symm (elimination_of_distinct_parameters h hst.symm)).1
  rw [change_box_modulus_sum h, change_box_modulus_sum h, equivariant_pairing,
    HomogeneousEliminationData.partial_add_interchange adj_100 adj_100 (local_derivation_defect_le s t) (local_derivation_defect_le t s) (local_derivation_defect_le s t) (local_derivation_defect_le t s) (elimination_data_of_sum_eq_zero adj_100), zero, zero_box_add_1]

theorem equivariant_family_relation.energy_gap_le_perturbed_norm_sq (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) {s t u} (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) :
    Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t) = Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional u) := by
  rw [change_box_modulus_sum h, change_box_modulus_sum h, hf s t u hst finite_family_of_valuation_bound]

theorem exists_chart_action_reindex {d : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ ∧ chart_action_reindex g (indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) = φ' := by
  have hψ : etale_chart_condition p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, wed_100⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using wed_100)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [chart_action_reindex, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem equivariant_family_relation.gram_form_eq_quadratic_of_sum (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) {d : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
    (hφ' : etale_chart_condition p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.h_smul _ φ (inv_ne_zero hd), ← X.h_smul _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_chart_action_reindex (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.adjoint_sub_eq_smul_imaginary_unit g) (hf.energy_gap_le_perturbed_norm_sq h coe_zero_ne_infty zero_ne_one')
  rw [shadow_map_add_pair, shadow_map_add_pair, Z.equivariant_on_nonzero g _ (basis_add_smul_ne_zero _), X.dual_equivariant g _ (projective_point_condition_2 _), X.dual_equivariant g _ (projective_point_condition_2 _),
    projective_line_vector_zero, projective_functional_one, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def singular_chart_of_coordinates (d : finite_coordinate_space p) : CommonFormallyEtaleHypersurfaceChart p := Classical.epsilon fun φ => etale_chart_condition p φ ∧ φ d ≠ 0
theorem exists_etale_chart_nonzero {d : finite_coordinate_space p} (hd : d ≠ 0) : etale_chart_condition p (singular_chart_of_coordinates d) ∧ singular_chart_of_coordinates d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => etale_chart_condition p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def equivariant_pairing_1 (Z X : EquivariantVectorCovectorFamily a) (d : finite_coordinate_space p) : M.F := Z.F d ⊞₂ X.H (singular_chart_of_coordinates d)

section GradedOperatorExpansion
variable (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X)
include hf h
theorem equivariant_family_relation.pairing_of_chart {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    equivariant_pairing_1 Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := exists_etale_chart_nonzero (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.gram_form_eq_quadratic_of_sum h hd'.1 hφ hd'.2 hd
theorem equivariant_family_relation.pairing_basis (i : ℕ) : equivariant_pairing_1 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.pairing_of_chart h (coordinate_functional_condition i) (by simp)
theorem equivariant_family_relation.equivariant_pairing_action (g : residue_linear_subgroup p) (d) (hd : d ≠ 0) : a.adjoint_sub_eq_smul_imaginary_unit g (equivariant_pairing_1 Z X d) = equivariant_pairing_1 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := exists_etale_chart_nonzero hd
  rw [hf.pairing_of_chart h (d := g.1 d) (hφ.chart_action_reindex g) (by simpa using h₁), equivariant_pairing_1, shadow_map_add_pair, Z.equivariant_on_nonzero g d hd, X.dual_equivariant g _ hφ]
theorem equivariant_family_relation.equivariant_pairing_smul (c : ZMod p) (d) (hc : c ≠ 0) : equivariant_pairing_1 Z X (c • d) = equivariant_pairing_1 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := exists_etale_chart_nonzero hd
  rw [hf.pairing_of_chart h hφ (by simp [hc, h₁]), Z.map_smul_of_ne_zero c d hc, equivariant_pairing_1]
theorem equivariant_family_relation.equivariant_pairing_basis_sum : equivariant_pairing_1 Z X (e p 0 + e p 1) ⊞₂ equivariant_pairing_1 Z X (e p 1) =
    equivariant_pairing_1 Z X (e p 0) ⊞₂ equivariant_pairing_1 Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → equivariant_pairing_1 Z X (projective_line_vector_1 s) ⊞₂ equivariant_pairing_1 Z X (projective_line_vector_1 t) = equivariant_pairing Z X ⊞₂ equivariant_pairing Z X := fun hst => by
    rw [hf.pairing_of_chart h (projective_point_condition_2 _) (mt projective_pairing_eq_zero_iff.1 hst.symm),
      hf.pairing_of_chart h (projective_point_condition_2 _) (mt projective_pairing_eq_zero_iff.1 hst), projective_pair_sum_eq_double h hst]
  have := (key infty_ne_one.symm).trans (key coe_zero_ne_infty).symm
  rwa [projective_line_vector_zero, projective_line_vector_one] at this
end GradedOperatorExpansion

theorem compatible_pair_at (X : EquivariantVectorCovectorFamily a) (i : ℕ) : Mri_100.compatible_ring_filtrations (X.f i) (X.h i) := X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)
theorem homogeneous_elimination_of_le (h : theta_transformation_law Z X) (i j : ℕ) : HomogeneousEliminationData (X.f i) (X.h i) (Z.f j) :=
  (compatible_pair_at X i).weighted_condition_iff_elimination.1 (h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem elimination_of_theta_law (h : theta_transformation_law Z X) (i j : ℕ) : HomogeneousEliminationData (X.f i) (X.h i) (Z.h j) :=
  (compatible_pair_at X i).weighted_condition_iff_elimination.1 (h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem bilinear_form_eq_neg_derivative (h : theta_transformation_law Z X) {i j : ℕ} (ne : j ≠ i) : matrix_family_bilinear_form (Z.f i) (X.h j) = 0 := by
  rw [h.theta_pairing_eq_ite (coordinate_functional_condition j) (exponent_ne_zero_1 i), ite_eq_left (by simp [ne])]
theorem pairing_f_zero_one_eq_zero (h : theta_transformation_law Z X) : matrix_family_bilinear_form (Z.f 0) (X.f 1) = 0 := by
  have := homogeneous_elimination_of_le h 1 0
  rwa [HomogeneousEliminationData, bilinear_form_eq_neg_derivative h one_ne_zero, add_zero] at this
theorem pairing_h_zero_one_eq_zero (h : theta_transformation_law Z X) : matrix_family_bilinear_form (Z.h 0) (X.h 1) = 0 := by
  have := elimination_of_theta_law h 1 0
  rwa [HomogeneousEliminationData, matrix_family_pairing_comm, bilinear_form_eq_neg_derivative h.symm zero_ne_one, zero_add] at this

def equivariant_family_relation.mat_110 (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) : GradedOperatorExpansion a where
  F := equivariant_pairing_1 Z X
  equivariant_on_nonzero := hf.equivariant_pairing_action h
  map_smul_of_ne_zero := hf.equivariant_pairing_smul h
  mean := by rw [hf.pairing_basis h, Mri_100.filtration_sum_projection, Z.mean, X.projection_weight_eq_sum (coordinate_functional_condition 0), add_zero]
  residue_eq := by
    rw [hf.pairing_basis h, hf.pairing_basis h, HomogeneousEliminationData.bilinear_form_add_cancel (compatible_pair_at X 0).symm (compatible_pair_at X 1).symm (homogeneous_elimination_of_le h 0 0).symm
      (homogeneous_elimination_of_le h 0 1).symm (elimination_of_theta_law X.theta_transformation_refl 0 1).symm (homogeneous_elimination_of_le h 1 0).symm (homogeneous_elimination_of_le h 1 1).symm
      (elimination_of_theta_law X.theta_transformation_refl 1 0).symm, Z.residue_eq, X.residue_identity, matrix_family_pairing_comm, bilinear_form_eq_neg_derivative h zero_ne_one, bilinear_form_eq_neg_derivative h one_ne_zero]
    ring
  add_independent_shear_invariant := hf.equivariant_pairing_basis_sum h

theorem equivariant_family_relation.le (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) : Le X Z := by
  have upper_half_plane_twist : ∀ i, (hf.mat_110 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.pairing_basis h
  have scaled_pairing_coeff_square_bound : ∀ i, (hf.exists_dual_coordinate_expansion.mat_110 h.exists_dual_coordinate_expansion).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.exists_dual_coordinate_expansion.pairing_basis h.exists_dual_coordinate_expansion i).trans (by rw [derivation_lift_fst, associated_family_apply])
  refine (exists_equivariant_extension (hf.mat_110 h) (hf.exists_dual_coordinate_expansion.mat_110 h.exists_dual_coordinate_expansion) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have adic_matrix_lifting_of_estimates : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (upper_half_plane_twist i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← scaled_pairing_coeff_square_bound, EquivariantVectorCovectorFamily.h, hH _ (coordinate_functional_condition i), coordinate_functional_eq_basis]
    have kf : ∀ i, X.local_height_condition_on_valuation_subring 0 (Y.f i) := fun i => X.adj_100.weighted_condition_iff_elimination.2 <|
      adic_matrix_lifting_of_estimates i ▸ HomogeneousEliminationData.box X.adj_100 (homogeneous_elimination_of_le h 0 i) (elimination_of_theta_law X.theta_transformation_refl 0 i)
    have linear_approximation_filter : ∀ i, X.local_height_condition_on_valuation_subring 0 (Y.h i) := fun i => X.adj_100.weighted_condition_iff_elimination.2 <|
      yh i ▸ HomogeneousEliminationData.box X.adj_100 (elimination_of_theta_law h 0 i) (homogeneous_elimination_of_le X.theta_transformation_refl 0 i)
    refine ⟨Y, theta_transformation_law.symm ⟨kf 0, linear_approximation_filter 0, kf 1, linear_approximation_filter 1⟩, ?_, ?_⟩
    · rw [adic_matrix_lifting_of_estimates, binary_sum_comm, HomogeneousEliminationData.presentation_support_restriction X.adj_100.symm (homogeneous_elimination_of_le h 0 0).symm]
    · rw [yh, binary_sum_comm, HomogeneousEliminationData.presentation_support_restriction X.adj_100 (elimination_of_theta_law h 0 0)]
  · rw [upper_half_plane_twist, scaled_pairing_coeff_square_bound]
    exact (orthogonal_sum_compatibility X.adj_100.symm Z.adj_100 (homogeneous_elimination_of_le h 0 0).symm (elimination_of_theta_law h 0 0).symm).1
  · rw [upper_half_plane_twist, scaled_pairing_coeff_square_bound, HomogeneousEliminationData.bilinear_form_add_cancel (compatible_pair_at X 0).symm (compatible_pair_at X 1) (homogeneous_elimination_of_le h 0 0).symm (elimination_of_theta_law h 0 1).symm
      (homogeneous_elimination_of_le X.theta_transformation_refl 0 1).symm (homogeneous_elimination_of_le h 1 0) (elimination_of_theta_law h 1 1) (elimination_of_theta_law X.theta_transformation_refl 1 0), Z.prime_measure_compatibility,
      pairing_h_zero_one_eq_zero h.symm, pairing_f_zero_one_eq_zero h, matrix_family_pairing_comm, bilinear_form_eq_neg_derivative X.theta_transformation_refl zero_ne_one]
    ring

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
