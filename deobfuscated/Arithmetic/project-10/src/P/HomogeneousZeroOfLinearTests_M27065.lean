module

public import P.ScalarExtensionOfValues_M60385

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
namespace PrimeMeasureOperators

def homogeneous_zero_of_linear_tests (u w : finite_coordinate_space p) (s : OnePoint (ZMod p)) : finite_coordinate_space p := s.elim w fun t => u + t • w
theorem projective_incidence_eq (v : finite_coordinate_space p) : projective_line_incidence v = homogeneous_zero_of_linear_tests (e p 0) (rescale_invariant_form subsequence_embedding v) := funext fun s => by cases s <;> rfl
theorem projective_line_vector_eq_rep : projective_line_vector_1 = homogeneous_zero_of_linear_tests (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem incidence_zero_eq_line_vector : projective_line_incidence (e p 0) = projective_line_vector_1 := by rw [projective_incidence_eq, projective_line_vector_eq_rep, reindex_basis, subsequence_embedding_eq_succ]
theorem projective_line_vector_zero : projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projective_line_vector_1]
theorem homogeneous_tests_equivariant (g : residue_linear_subgroup p) (u w : finite_coordinate_space p) (s) : g.1 (homogeneous_zero_of_linear_tests u w s) = homogeneous_zero_of_linear_tests (g.1 u) (g.1 w) s := by
  cases s <;> simp [homogeneous_zero_of_linear_tests]
theorem coordinate_rescale_eq_zero (v : finite_coordinate_space p) : indexed_coordinate_functional p 0 (rescale_invariant_form subsequence_embedding v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem projective_incidence_ne_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) (s) : projective_line_incidence v s ≠ 0 := by
  cases s with
  | infty => exact fun h => wed_100 (up_injective_1 subsequence_embedding (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [projective_line_incidence, coordinate_rescale_eq_zero] using congrArg (indexed_coordinate_functional p 0) h
theorem exists_residue_action_of_coordinate_one {u : finite_coordinate_space p} {i : ℕ} (h : indexed_coordinate_functional p i u = 1) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![u] ![indexed_coordinate_functional p i] (by simp [coordinate_functional_condition]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem exists_map_basis_to_projective_vector (s : OnePoint (ZMod p)) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s := by
  cases s with
  | infty => exact exists_residue_action_of_coordinate_one (i := 1) (by simp [projective_line_vector_1])
  | coe s => exact exists_residue_action_of_coordinate_one (i := 0) (by simp [projective_line_vector_1])
theorem exists_subgroup_map_basis_pair {u w : finite_coordinate_space p} {i k : ℕ} (h₁ : indexed_coordinate_functional p i u = 1) (h₂ : indexed_coordinate_functional p i w = 0) (h₃ : indexed_coordinate_functional p k u = 0)
    (h₄ : indexed_coordinate_functional p k w = 1) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![u, w] ![indexed_coordinate_functional p i, indexed_coordinate_functional p k] (by simp [coordinate_functional_condition])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem projective_incidence_equivariant (g : residue_linear_subgroup p) (v : finite_coordinate_space p) (s) : (exists_reindex_transcendence_basis p subsequence_embedding g).1 (projective_line_incidence v s) = projective_line_incidence (g.1 v) s := by
  rw [projective_incidence_eq, projective_incidence_eq, homogeneous_tests_equivariant, reindex_apply_rescale, reindex_fixes_basis_outside_range subsequence_embedding g (by simp)]

theorem exists_two_other_distinct_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem exists_projective_dilation {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem exists_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem extend_algebraically_independent_coordinates (s : OnePoint (ZMod p)) : ∃ (g : residue_linear_subgroup p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : EquivariantVectorCovectorFamily a) c, a.adjoint_sub_eq_smul_imaginary_unit g (Y.F (projective_line_vector_1 c)) = Y.F (projective_line_vector_1 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_distinct_points ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_distinct_points s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := residue_linear_subgroup.exists_projective_map_of_distinct_triples h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.equivariant_on_nonzero g _ (basis_add_smul_ne_zero c), eq, Y.map_smul_of_ne_zero r _ hr, hπ]

variable (X : EquivariantVectorCovectorFamily a)
theorem action_fixes_initial_vector (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (X.f 0) = X.f 0 := by
  rw [f, X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), reindex_fixes_basis_outside_range subsequence_embedding g (by simp)]
theorem action_fixes_initial_covector (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (X.h 0) = X.h 0 :=
  (X.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg X.H (reindex_fixes_coordinate_outside_range subsequence_embedding g (by simp)))
theorem elementary_transform_swap (i k n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 n), residue_elementary_transform, measure_relation_eq]
theorem elementary_transform_swap_1 (i k n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.dual_equivariant _ _ (coordinate_functional_condition n)).trans (congrArg X.H (chart_action_perm _ _ n))
theorem incidence_equivariant_scaling {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : finite_coordinate_space p) (s) :
    X.F (projective_line_incidence (r • v) s) = X.F (projective_line_incidence v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, projective_line_incidence, _root_.map_smul, X.map_smul_of_ne_zero r _ hr]
  | coe s => simp only [h₂, projective_line_incidence, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem elementary_transform_dual_coordinate {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.change_box_modulus s) = X.change_box_modulus (γ • s) := by
  have form := etale_chart_of_ne_zero (basis_add_smul_ne_zero s)
  have vec := chart_coordinate_ne_zero_1 (projective_point_condition_2 s)
  rw [change_box_modulus, change_box_modulus, dual_expansion_apply, dual_expansion_apply_chart X (projective_point_condition_2 s), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul, map_binary_sum, binary_sum_comm]
  change _ • (a.adjoint_sub_eq_smul_imaginary_unit _ _ ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit _ _) = _
  rw [X.equivariant_on_nonzero _ _ vec, X.dual_equivariant _ _ form]
  have he (n) : (residue_elementary_transform p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := measure_relation_eq _ _ n
  have hs (n) : indexed_coordinate_functional p n ∘ₗ (residue_elementary_transform p 0 1).1.symm.toLinearMap = indexed_coordinate_functional p (Equiv.swap 0 1 n) := chart_action_perm _ _ n
  cases s with
  | infty => simp [h₁, projective_line_vector_1, projective_functional, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (indexed_coordinate_functional p 1) h
    have vec : chart_coordinate_1 (projective_functional (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← chart_coordinate_of_coordinates ne, chart_of_coordinates_add, chart_smul, chart_smul, basis_eq_coordinate_functional, basis_eq_coordinate_functional, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.map_smul_of_ne_zero (-1) (projective_line_vector_1 _) neg, ← X.h_smul (-1) (projective_functional _) neg]
    simp [projective_line_vector_1, projective_functional, he, hs, chart_of_coordinates_add, chart_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem local_height_zero_left (i : ℕ) : X.local_height_condition_on_valuation_subring 0 (X.f i) := by
  refine X.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem local_height_zero_right (i : ℕ) : X.local_height_condition_on_valuation_subring 0 (X.h i) := by
  refine X.theta_transformation_refl.weighted_matrix_of_theta_law (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem homogeneous_elimination_family (i : ℕ) : HomogeneousEliminationData (X.f 0) (X.h 0) (X.f i) := (X.adj_100.filtration_split_iff _).1 (local_height_zero_left X i)
theorem elimination_data_of_index (i : ℕ) : HomogeneousEliminationData (X.f 0) (X.h 0) (X.h i) := (X.adj_100.filtration_split_iff _).1 (local_height_zero_right X i)
theorem local_height_left : X.local_height_condition_on_valuation_subring 0 X.V := (X.adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.box X.adj_100 (homogeneous_elimination_family X 0) (homogeneous_elimination_family X 1))
theorem local_height_right : X.local_height_condition_on_valuation_subring 0 X.V' := (X.adj_100.filtration_split_iff _).2 (HomogeneousEliminationData.box X.adj_100 (elimination_data_of_index X 0) (elimination_data_of_index X 1))
theorem weighted_projective_vector (s) : Mri_100.weighted_witt_matrix_condition X.V X.V' (X.F (projective_line_vector_1 s)) := (X.theta_transformation_refl.weighted_conditions_of_theta_law s).2.1
theorem homogeneous_elimination_data_1 : HomogeneousEliminationData X.V X.V' (X.f 0) := by
  have := weighted_projective_vector X (0 : ZMod p)
  rw [projective_line_vector_zero] at this
  exact (X.compatible_vector_covector_pair.filtration_split_iff _).1 this
theorem elimination_data_initial : HomogeneousEliminationData X.V X.V' (X.h 0) := (X.compatible_vector_covector_pair.filtration_split_iff _).1 (X.theta_transformation_refl.weighted_conditions_of_theta_law OnePoint.infty).2.2
theorem filtration_one_eq_sum : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [binary_sum_comm, V, binary_sum_comm (X.f 0), HomogeneousEliminationData.presentation_support_restriction X.adj_100 (homogeneous_elimination_family X 1)]
theorem first_step_eq_sum : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [binary_sum_comm, V', binary_sum_comm (X.h 0), HomogeneousEliminationData.presentation_support_restriction ((binary_sum_comm _ _).trans X.adj_100) (elimination_data_of_index X 1).symm]
theorem bilinear_form_change_box_zero (s) : matrix_family_bilinear_form X.V (X.change_box_modulus s) = 0 := by
  have par (s) : HomogeneousEliminationData X.V X.V' (X.change_box_modulus s) := (X.compatible_vector_covector_pair.filtration_split_iff _).1 (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1
  have pair {s t} (h : s ≠ t) : matrix_family_bilinear_form X.V (X.change_box_modulus s) + matrix_family_bilinear_form X.V (X.change_box_modulus t) = 0 := by
    rw [← HomogeneousEliminationData.pairing_add_of_complementary X.compatible_vector_covector_pair (par s) (par t), show X.change_box_modulus s ⊞₂ X.change_box_modulus t = 0 from X.compatible_pair_of_ne_1 h, bilinear_form_zero_right]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_distinct_points s
  linarith [pair h₁, pair h₂, pair h₃]
theorem projective_pairing_eq_square (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) X.V = isi_100 (X.f 0) ^ 2 := by
  have par : HomogeneousEliminationData X.V X.V' (X.change_box_modulus s) := (X.compatible_vector_covector_pair.filtration_split_iff _).1 (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1
  have h_loc_2397 : isi_100 X.V ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
    rw [V, norm_add_sq_1, X.residue_eq, X.residue_model_values_eq (exponent_ne_zero_1 1)]; ring
  rw [← (X.change_box_add_half s).1, matrix_family_pairing_comm, HomogeneousEliminationData.pairing_add_of_complementary X.compatible_vector_covector_pair par ((elimination_data_of_sum_eq_zero X.compatible_vector_covector_pair).smul _), bilinear_form_change_box_zero,
    matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, h_loc_2397]
  push_cast; ring
theorem projective_pairing_f_zero (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact exists_subgroup_map_basis_pair (i := 1) (k := 2) (by simp [projective_line_vector_1]) (by simp) (by simp [projective_line_vector_1]) (by simp)
    | coe s => exact exists_subgroup_map_basis_pair (i := 0) (k := 2) (by simp [projective_line_vector_1]) (by simp) (by simp [projective_line_vector_1]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), ← X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 1), AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, X.residue_eq]
theorem projective_pairing_h_zero (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) (X.h 2) = 0 := by
  classical
  rw [h, X.theta_transformation_refl.theta_pairing_eq_ite (coordinate_functional_condition 2) (basis_add_smul_ne_zero s), ite_eq_left (by cases s <;> simp [projective_line_vector_1])]

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
