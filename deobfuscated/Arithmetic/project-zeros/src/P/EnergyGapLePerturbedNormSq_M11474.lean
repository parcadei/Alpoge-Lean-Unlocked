module

public import P.ExistsDualCoordinateExpansion_M56694
import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
  {X Y Z : EquivariantVectorCovectorFamily a}

theorem half_scale_of_theta_transformation (h : theta_transformation_law Z X) (s) :
    HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.change_box_modulus s) :=
  (X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (h.weighted_conditions_of_theta_law s).1).bilinear_rat_smul_left _

theorem half_scale_elimination_data (h : theta_transformation_law Z X) :
    HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    HomogeneousEliminationData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.weighted_conditions_of_theta_law s).2
  have eventually_weighted_matrix_condition := X.compatible_vector_covector_pair.weighted_matrix_condition_add_2 (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have h_loc_19168 := X.compatible_vector_covector_pair.weighted_matrix_condition_add_2 (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [projective_line_vector_zero, projective_value_zero] at eventually_weighted_matrix_condition h_loc_19168
  exact ⟨((X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 eventually_weighted_matrix_condition).smul _).bilinear_rat_smul_left _,
    ((X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 h_loc_19168).smul _).bilinear_rat_smul_left _⟩

def equivariant_pairing (Z X : EquivariantVectorCovectorFamily a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem change_box_modulus_sum (h : theta_transformation_law Z X) (s t) :
    Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t) = (Z.change_box_modulus s ⊞₂ X.change_box_modulus t) ⊞₂ equivariant_pairing Z X := by
  rw [← (Z.change_box_add_half s).1, ← (X.change_box_add_half t).2, HomogeneousEliminationData.partial_add_interchange (Z.compatible_vector_covector_pair.smul _)
    (X.compatible_vector_covector_pair.symm.smul _) (half_scale_of_theta_transformation Z.theta_transformation_refl s) (half_scale_of_theta_transformation h.symm t) (half_scale_of_theta_transformation h s).symm
    (half_scale_of_theta_transformation X.theta_transformation_refl t).symm (half_scale_elimination_data h).1.symm, equivariant_pairing]

theorem projective_pair_sum_eq_double (h : theta_transformation_law Z X) {s t} (hst : s ≠ t) :
    (Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t)) ⊞₂ (Z.F (projective_line_vector_1 t) ⊞₂ X.H (projective_functional s)) =
      equivariant_pairing Z X ⊞₂ equivariant_pairing Z X := by
  have o : equivariant_pairing Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (orthogonal_sum_compatibility (X.compatible_vector_covector_pair.symm.smul _) (Z.compatible_vector_covector_pair.smul _) (half_scale_elimination_data h).1.symm (half_scale_elimination_data h).2.symm).1
  have k : ∀ s t, HomogeneousEliminationData (equivariant_pairing Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.change_box_modulus s ⊞₂ X.change_box_modulus t) := fun s t =>
    (orthogonal_sum_compatibility (X.compatible_vector_covector_pair.symm.smul _) (Z.compatible_vector_covector_pair.smul _) (half_scale_elimination_data h).1.symm (half_scale_elimination_data h).2.symm).2 _
      (HomogeneousEliminationData.box (X.compatible_vector_covector_pair.smul _) (half_scale_of_theta_transformation h s) (half_scale_of_theta_transformation X.theta_transformation_refl t)).symm
      (HomogeneousEliminationData.box (Z.compatible_vector_covector_pair.smul _) (half_scale_of_theta_transformation Z.theta_transformation_refl s) (half_scale_of_theta_transformation h.symm t))
  rw [change_box_modulus_sum h, change_box_modulus_sum h, HomogeneousEliminationData.partial_add_interchange o o (k s t) (k t s) (k s t) (k t s) (elimination_data_of_sum_eq_zero o),
    (orthogonal_sum_compatibility (X.compatible_pair_of_ne_1 hst.symm) (Z.compatible_pair_of_ne_1 hst) (theta_transform_change_modulus h hst.symm) (elimination_of_distinct_parameters h hst.symm)).1,
    zero_box_add_1]

theorem equivariant_family_relation.energy_gap_le_perturbed_norm_sq (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) {s t u} (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) :
    Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional t) = Z.F (projective_line_vector_1 s) ⊞₂ X.H (projective_functional u) := by
  rw [change_box_modulus_sum h, change_box_modulus_sum h, hf s t u hst finite_family_of_valuation_bound]

theorem exists_chart_action_reindex {d : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ ∧
      chart_action_reindex g (indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) = φ' := by
  obtain ⟨v, wed_100⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ wed_100]⟩
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem equivariant_family_relation.gram_form_eq_quadratic_of_sum (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) {d : finite_coordinate_space p} {φ φ' : CommonFormallyEtaleHypersurfaceChart p}
    (hφ : etale_chart_condition p φ) (hφ' : etale_chart_condition p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.h_smul _ φ (inv_ne_zero hd), ← X.h_smul _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_chart_action_reindex (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.energy_gap_le_perturbed_norm_sq h coe_zero_ne_infty (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.adjoint_sub_eq_smul_imaginary_unit g (X.H (projective_functional OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.dual_equivariant g (projective_functional OnePoint.infty) (projective_point_condition_2 _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.adjoint_sub_eq_smul_imaginary_unit g (X.H (projective_functional ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.dual_equivariant g _ (projective_point_condition_2 _), projective_functional_one]; exact congrArg X.H h₂.symm
  rw [projective_line_vector_zero] at key; rw [e₁, e₂, ← h₀, ← Z.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), ← shadow_map_add_pair, ← shadow_map_add_pair, key]

def singular_chart_of_coordinates (d : finite_coordinate_space p) : CommonFormallyEtaleHypersurfaceChart p := Classical.epsilon fun φ => etale_chart_condition p φ ∧ φ d ≠ 0
theorem exists_etale_chart_nonzero {d : finite_coordinate_space p} (hd : d ≠ 0) : etale_chart_condition p (singular_chart_of_coordinates d) ∧ singular_chart_of_coordinates d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : CommonFormallyEtaleHypersurfaceChart p => etale_chart_condition p φ ∧ φ d ≠ 0)
    ⟨indexed_coordinate_functional p n, coordinate_functional_condition n, hn⟩

def equivariant_pairing_1 (Z X : EquivariantVectorCovectorFamily a) (d : finite_coordinate_space p) : M.F := Z.F d ⊞₂ X.H (singular_chart_of_coordinates d)

section GradedOperatorExpansion
variable (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X)
include hf h
theorem equivariant_family_relation.pairing_of_chart {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d ≠ 0) :
    equivariant_pairing_1 Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.gram_form_eq_quadratic_of_sum h (exists_etale_chart_nonzero hd₀).1 hφ (exists_etale_chart_nonzero hd₀).2 hd

theorem equivariant_family_relation.pairing_basis (i : ℕ) : equivariant_pairing_1 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.pairing_of_chart h (coordinate_functional_condition i) (by simp)

theorem equivariant_family_relation.equivariant_pairing_action (g : residue_linear_subgroup p) (d) (hd : d ≠ 0) :
    a.adjoint_sub_eq_smul_imaginary_unit g (equivariant_pairing_1 Z X d) = equivariant_pairing_1 Z X (g.1 d) := by
  obtain ⟨hφ, h_diff_31⟩ := exists_etale_chart_nonzero hd
  rw [equivariant_pairing_1, shadow_map_add_pair, Z.equivariant_on_nonzero g d hd, X.dual_equivariant g _ hφ]
  exact (hf.pairing_of_chart h (hφ.chart_action_reindex g) (by simpa using h_diff_31)).symm

theorem equivariant_family_relation.equivariant_pairing_smul (c : ZMod p) (d) (hc : c ≠ 0) : equivariant_pairing_1 Z X (c • d) = equivariant_pairing_1 Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, h_diff_31⟩ := exists_etale_chart_nonzero hd
  rw [hf.pairing_of_chart h hφ (by simp [h_diff_31, hc]), Z.map_smul_of_ne_zero c d hc, equivariant_pairing_1]

theorem equivariant_family_relation.equivariant_pairing_basis_sum : equivariant_pairing_1 Z X (e p 0 + e p 1) ⊞₂ equivariant_pairing_1 Z X (e p 1) =
    equivariant_pairing_1 Z X (e p 0) ⊞₂ equivariant_pairing_1 Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → equivariant_pairing_1 Z X (projective_line_vector_1 s) ⊞₂ equivariant_pairing_1 Z X (projective_line_vector_1 t) = equivariant_pairing Z X ⊞₂ equivariant_pairing Z X :=
    fun s t hst => by
      rw [hf.pairing_of_chart h (projective_point_condition_2 t) (mt projective_pairing_eq_zero_iff.1 hst.symm),
        hf.pairing_of_chart h (projective_point_condition_2 s) (mt projective_pairing_eq_zero_iff.1 hst), projective_pair_sum_eq_double h hst]
  rw [← projective_line_vector_one, ← projective_line_vector_zero]
  exact (k _ _ infty_ne_one.symm).trans (k _ _ coe_zero_ne_infty).symm

end GradedOperatorExpansion

theorem compatible_pair_at (X : EquivariantVectorCovectorFamily a) (i : ℕ) : Mri_100.compatible_ring_filtrations (X.f i) (X.h i) :=
  X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp)

theorem homogeneous_elimination_of_le (h : theta_transformation_law Z X) (i j : ℕ) : HomogeneousEliminationData (X.f i) (X.h i) (Z.f j) := by
  refine (compatible_pair_at X i).weighted_condition_iff_elimination.1 (h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem elimination_of_theta_law (h : theta_transformation_law Z X) (i j : ℕ) : HomogeneousEliminationData (X.f i) (X.h i) (Z.h j) := by
  refine (compatible_pair_at X i).weighted_condition_iff_elimination.1 (h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem bilinear_form_eq_neg_derivative (h : theta_transformation_law Z X) {i j : ℕ} (ne : j ≠ i) : matrix_family_bilinear_form (Z.f i) (X.h j) = 0 := by
  rw [h.theta_pairing_eq_ite (coordinate_functional_condition j) (exponent_ne_zero_1 i)]; simp [ne]

theorem pairing_f_zero_one_eq_zero (h : theta_transformation_law Z X) : matrix_family_bilinear_form (Z.f 0) (X.f 1) = 0 :=
  h.pairing_eq_zero_of_independent (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (indexed_coordinate_functional p 0) hst, by simpa using congrArg (indexed_coordinate_functional p 1) hst⟩)

theorem pairing_h_zero_one_eq_zero (h : theta_transformation_law Z X) : matrix_family_bilinear_form (Z.h 0) (X.h 1) = 0 :=
  h.pairing_eq_zero_of_linear_independent (coordinate_functional_condition 0) (coordinate_functional_condition 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def equivariant_family_relation.mat_110 (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) : GradedOperatorExpansion a where
  F := equivariant_pairing_1 Z X
  equivariant_on_nonzero := hf.equivariant_pairing_action h
  map_smul_of_ne_zero := hf.equivariant_pairing_smul h
  mean := by rw [hf.pairing_basis h, Mri_100.filtration_sum_projection, Z.mean, X.projection_weight_eq_sum (coordinate_functional_condition 0), add_zero]
  residue_eq := by
    rw [hf.pairing_basis h, hf.pairing_basis h, HomogeneousEliminationData.bilinear_form_add_cancel (compatible_pair_at X 0).symm (compatible_pair_at X 1).symm
      (homogeneous_elimination_of_le h 0 0).symm (homogeneous_elimination_of_le h 0 1).symm (elimination_of_theta_law X.theta_transformation_refl 0 1).symm (homogeneous_elimination_of_le h 1 0).symm
      (homogeneous_elimination_of_le h 1 1).symm (elimination_of_theta_law X.theta_transformation_refl 1 0).symm, Z.residue_eq, X.residue_identity, matrix_family_pairing_comm,
      bilinear_form_eq_neg_derivative h zero_ne_one, bilinear_form_eq_neg_derivative h one_ne_zero]; ring
  add_independent_shear_invariant := hf.equivariant_pairing_basis_sum h

theorem equivariant_family_relation.le (hf : equivariant_family_relation Z X) (h : theta_transformation_law Z X) : Le X Z := by
  have hQ : ∀ i, (hf.mat_110 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.pairing_basis h
  have hQ' : ∀ i, (hf.exists_dual_coordinate_expansion.mat_110 h.exists_dual_coordinate_expansion).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.exists_dual_coordinate_expansion.pairing_basis h.exists_dual_coordinate_expansion i).trans (by rw [derivation_lift_fst, associated_family_apply])
  have o : Mri_100.compatible_ring_filtrations (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (orthogonal_sum_compatibility (compatible_pair_at X 0).symm Z.adj_100 (homogeneous_elimination_of_le h 0 0).symm (elimination_of_theta_law h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := exists_equivariant_extension (hf.mat_110 h) (hf.exists_dual_coordinate_expansion.mat_110 h.exists_dual_coordinate_expansion)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', HomogeneousEliminationData.bilinear_form_add_cancel (compatible_pair_at X 0).symm (compatible_pair_at X 1) (homogeneous_elimination_of_le h 0 0).symm
        (elimination_of_theta_law h 0 1).symm (homogeneous_elimination_of_le X.theta_transformation_refl 0 1).symm (homogeneous_elimination_of_le h 1 0) (elimination_of_theta_law h 1 1)
        (elimination_of_theta_law X.theta_transformation_refl 1 0), Z.prime_measure_compatibility, pairing_h_zero_one_eq_zero h.symm, pairing_f_zero_one_eq_zero h, matrix_family_pairing_comm (X.h 0),
        bilinear_form_eq_neg_derivative X.theta_transformation_refl zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (indexed_coordinate_functional p i) = _; rw [hH _ (coordinate_functional_condition i), coordinate_functional_eq_basis, hQ']
  have k : ∀ z, HomogeneousEliminationData (Z.f 0) (Z.h 0) z → HomogeneousEliminationData (X.h 0) (X.f 0) z → D.local_height_condition_on_valuation_subring 0 z := fun z hz hx => by
    show Mri_100.weighted_witt_matrix_condition (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.weighted_condition_iff_elimination.2
      ((orthogonal_sum_compatibility (compatible_pair_at X 0).symm Z.adj_100 (homogeneous_elimination_of_le h 0 0).symm (elimination_of_theta_law h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (homogeneous_elimination_of_le h.symm 0 0) (homogeneous_elimination_of_le X.theta_transformation_refl 0 0).symm,
    k _ (elimination_of_theta_law h.symm 0 0) (elimination_of_theta_law X.theta_transformation_refl 0 0).symm, k _ (homogeneous_elimination_of_le h.symm 0 1)
    (homogeneous_elimination_of_le X.theta_transformation_refl 0 1).symm, k _ (elimination_of_theta_law h.symm 0 1) (elimination_of_theta_law X.theta_transformation_refl 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, binary_sum_comm (X.f 0), HomogeneousEliminationData.presentation_support_restriction (compatible_pair_at X 0).symm (homogeneous_elimination_of_le h 0 0).symm]
  · rw [hD', binary_sum_comm (X.h 0), HomogeneousEliminationData.presentation_support_restriction (compatible_pair_at X 0) (elimination_of_theta_law h 0 0)]

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
