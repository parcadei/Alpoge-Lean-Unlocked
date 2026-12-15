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
theorem projective_incidence_eq (v : finite_coordinate_space p) : projective_line_incidence v = homogeneous_zero_of_linear_tests (e p 0) (rescale_invariant_form subsequence_embedding v) := by
  funext s; cases s <;> rfl
theorem projective_line_vector_eq_rep : projective_line_vector_1 = homogeneous_zero_of_linear_tests (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem incidence_zero_eq_line_vector : projective_line_incidence (e p 0) = projective_line_vector_1 := by funext s; cases s <;> simp [projective_line_incidence, projective_line_vector_1]
theorem projective_line_vector_zero : projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projective_line_vector_1]
theorem homogeneous_tests_equivariant (g : residue_linear_subgroup p) (u w : finite_coordinate_space p) (s) :
    g.1 (homogeneous_zero_of_linear_tests u w s) = homogeneous_zero_of_linear_tests (g.1 u) (g.1 w) s := by
  cases s <;> simp [homogeneous_zero_of_linear_tests]
theorem coordinate_rescale_eq_zero (v : finite_coordinate_space p) : indexed_coordinate_functional p 0 (rescale_invariant_form subsequence_embedding v) = 0 := by
  simp only [indexed_coordinate_functional, rescale_invariant_form, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [subsequence_embedding])
theorem projective_incidence_ne_zero {v : finite_coordinate_space p} (wed_100 : v ≠ 0) (s) : projective_line_incidence v s ≠ 0 := by
  cases s with
  | infty => exact fun h => wed_100 (up_injective_1 subsequence_embedding (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [projective_line_incidence, coordinate_rescale_eq_zero] using congrArg (indexed_coordinate_functional p 0) h
theorem exists_residue_action_of_coordinate_one {u : finite_coordinate_space p} {i : ℕ} (h : indexed_coordinate_functional p i u = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 1) ![u] ![indexed_coordinate_functional p i]
    (fun j => by fin_cases j; exact coordinate_functional_condition i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem exists_map_basis_to_projective_vector (s : OnePoint (ZMod p)) : ∃ g : residue_linear_subgroup p, g.1 (e p 0) = projective_line_vector_1 s := by
  cases s with
  | infty => exact exists_residue_action_of_coordinate_one (i := 1) (by simp [projective_line_vector_1])
  | coe t => exact exists_residue_action_of_coordinate_one (i := 0) (by simp [projective_line_vector_1])
theorem exists_subgroup_map_basis_pair {u w : finite_coordinate_space p} {i k : ℕ} (h₁ : indexed_coordinate_functional p i u = 1) (h₂ : indexed_coordinate_functional p i w = 0)
    (h₃ : indexed_coordinate_functional p k u = 0) (h₄ : indexed_coordinate_functional p k w = 1) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 2) ![u, w] ![indexed_coordinate_functional p i, indexed_coordinate_functional p k]
    (fun j => by fin_cases j <;> exact coordinate_functional_condition _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem zero_not_mem_range_subsequence_embedding : (0 : ℕ) ∉ Set.range subsequence_embedding := by
  rintro ⟨n, hn⟩; simp at hn
theorem projective_incidence_equivariant (g : residue_linear_subgroup p) (v : finite_coordinate_space p) (s) :
    (exists_reindex_transcendence_basis p subsequence_embedding g).1 (projective_line_incidence v s) = projective_line_incidence (g.1 v) s := by
  cases s <;> simp [projective_line_incidence, reindex_apply_rescale, reindex_fixes_basis_outside_range subsequence_embedding g zero_not_mem_range_subsequence_embedding]
theorem exists_two_other_distinct_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem exists_projective_dilation {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem exists_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem extend_algebraically_independent_coordinates (s : OnePoint (ZMod p)) : ∃ (g : residue_linear_subgroup p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : EquivariantVectorCovectorFamily a) c, a.adjoint_sub_eq_smul_imaginary_unit g (Y.F (projective_line_vector_1 c)) = Y.F (projective_line_vector_1 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_distinct_points ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_distinct_points s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := residue_linear_subgroup.exists_projective_map_of_distinct_triples h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, mem_bot_of_is_algebraic⟩ := (hg c).1
  rw [Y.equivariant_on_nonzero g _ (basis_add_smul_ne_zero c), mem_bot_of_is_algebraic, Y.map_smul_of_ne_zero r _ hr, hπ]
variable (X : EquivariantVectorCovectorFamily a)
theorem action_fixes_initial_vector (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (X.f 0) = X.f 0 := by
  rw [X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), reindex_fixes_basis_outside_range subsequence_embedding g zero_not_mem_range_subsequence_embedding]
theorem action_fixes_initial_covector (g : residue_linear_subgroup p) : a.adjoint_sub_eq_smul_imaginary_unit (exists_reindex_transcendence_basis p subsequence_embedding g) (X.h 0) = X.h 0 :=
  (X.dual_equivariant _ _ (coordinate_functional_condition 0)).trans (congrArg X.H (reindex_fixes_coordinate_outside_range subsequence_embedding g zero_not_mem_range_subsequence_embedding))
theorem elementary_transform_swap (i k n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 n)).trans (congrArg X.F (measure_relation_eq _ _ n))
theorem elementary_transform_swap_1 (i k n : ℕ) : a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.dual_equivariant _ _ (coordinate_functional_condition n)).trans (congrArg X.H (chart_action_perm _ _ n))
theorem incidence_equivariant_scaling {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : finite_coordinate_space p) (s) :
    X.F (projective_line_incidence (r • v) s) = X.F (projective_line_incidence v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [projective_line_incidence, map_smul] using X.map_smul_of_ne_zero r _ hr
  | coe t => rw [h₂ t]; simp only [projective_line_incidence, map_smul, _root_.smul_smul, mul_comm t r]
private theorem projective_vector_neg (s : ZMod p) :
    (residue_elementary_transform p 0 1).1 (chart_coordinate_1 (projective_functional (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projective_line_vector_1 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : projective_functional (s : OnePoint (ZMod p)) = chart_of_coordinates (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [chart_of_coordinates_add, chart_smul, chart_smul, basis_eq_coordinate_functional, basis_eq_coordinate_functional]
    simp only [projective_functional, neg_one_smul, sub_eq_add_neg]
  have eva_108 : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : finite_coordinate_space p => v 1) h
  rw [hw, chart_coordinate_of_coordinates eva_108]
  simp only [residue_elementary_transform, map_add, map_smul, measure_relation_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    projective_line_vector_1]
  module
private theorem projective_functional_neg (s : ZMod p) :
    chart_action_reindex (residue_elementary_transform p 0 1) (chart_of_coordinates (projective_line_vector_1 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • projective_functional ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have wed_100 : chart_of_coordinates (projective_line_vector_1 (s : OnePoint (ZMod p))) = indexed_coordinate_functional p 0 + s • indexed_coordinate_functional p 1 := by
    simp only [projective_line_vector_1, chart_of_coordinates_add, chart_smul, basis_eq_coordinate_functional]
  rw [wed_100]
  simp only [chart_action_reindex, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := chart_action_perm (p := p) (Equiv.swap 0 1) (eventually_swap_eq 0 1) 0
  have h1 := chart_action_perm (p := p) (Equiv.swap 0 1) (eventually_swap_eq 0 1) 1
  simp only [chart_action_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [residue_elementary_transform, h0, h1, projective_functional]
  module
theorem elementary_transform_dual_coordinate {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.exists_dual_coordinate_expansion.change_box_modulus s) = X.change_box_modulus (γ • s) := by
  have h_loc_2669 : ∀ (x y : M.F) (t : ℝ≥0), a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (t • (x ⊞₂ y)) =
      t • (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) y) := by
    intros; simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul, map_binary_sum]
  have h_loc_19813 : ∀ φ, etale_chart_condition p φ →
      a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 0 1) (X.H φ) = X.H (chart_action_reindex (residue_elementary_transform p 0 1) φ) := fun φ hφ => X.dual_equivariant _ φ hφ
  simp only [EquivariantVectorCovectorFamily.change_box_modulus]
  rw [dual_expansion_apply X, dual_expansion_apply_chart X (projective_point_condition_2 s), h_loc_2669, h_loc_19813 _ (etale_chart_of_ne_zero (basis_add_smul_ne_zero s)),
    X.equivariant_on_nonzero _ _ (chart_coordinate_ne_zero_1 (projective_point_condition_2 s)), binary_sum_comm]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, projective_functional, projective_line_vector_1, coordinate_functional_eq_basis, basis_eq_coordinate_functional, residue_elementary_transform, measure_relation_eq, chart_action_perm,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, projective_vector_neg, projective_functional_neg, X.map_smul_of_ne_zero _ _ (by simp),
      X.h_smul _ _ (by simp)]
theorem local_height_zero_left (i : ℕ) : X.local_height_condition_on_valuation_subring 0 (X.f i) := by
  refine X.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition 0) (by simp) (exponent_ne_zero_1 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordinate_functional_apply_basis, Ne.symm hi])
theorem local_height_zero_right (i : ℕ) : X.local_height_condition_on_valuation_subring 0 (X.h i) := by
  refine X.theta_transformation_refl.weighted_matrix_of_theta_law (coordinate_functional_condition 0) (by simp) (coordinate_functional_condition i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [coordinate_functional_apply_basis, hi])
theorem homogeneous_elimination_family (i : ℕ) : HomogeneousEliminationData (X.f 0) (X.h 0) (X.f i) := X.adj_100.weighted_condition_iff_elimination.1 (local_height_zero_left X i)
theorem elimination_data_of_index (i : ℕ) : HomogeneousEliminationData (X.f 0) (X.h 0) (X.h i) := X.adj_100.weighted_condition_iff_elimination.1 (local_height_zero_right X i)
theorem local_height_left : X.local_height_condition_on_valuation_subring 0 X.V := X.adj_100.weighted_matrix_condition_add_2 (local_height_zero_left X 0) (local_height_zero_left X 1)
theorem local_height_right : X.local_height_condition_on_valuation_subring 0 X.V' := X.adj_100.weighted_matrix_condition_add_2 (local_height_zero_right X 0) (local_height_zero_right X 1)
theorem weighted_projective_vector (s) : Mri_100.weighted_witt_matrix_condition X.V X.V' (X.F (projective_line_vector_1 s)) := (X.theta_transformation_refl.weighted_conditions_of_theta_law s).2.1
theorem homogeneous_elimination_data_1 : HomogeneousEliminationData X.V X.V' (X.f 0) :=
  X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (by simpa only [projective_line_vector_zero] using weighted_projective_vector X (0 : ZMod p))
theorem elimination_data_initial : HomogeneousEliminationData X.V X.V' (X.h 0) :=
  X.compatible_vector_covector_pair.weighted_condition_iff_elimination.1 (X.theta_transformation_refl.weighted_conditions_of_theta_law OnePoint.infty).2.2
theorem filtration_one_eq_sum : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.adj_100.double_translate_eq_self (local_height_zero_left X 1)
  rw [binary_sum_comm (X.f 1) (X.f 0), binary_sum_comm (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem first_step_eq_sum : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.adj_100.symm.double_translate_eq_self (local_height_zero_right X 1).symm
  rw [binary_sum_comm (X.h 1) (X.h 0), binary_sum_comm (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem vector_value_square_eq_twice : isi_100 X.V ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
  rw [EquivariantVectorCovectorFamily.V, norm_add_sq_1, X.residue_model_values_eq (exponent_ne_zero_1 1), X.residue_eq]
  ring
theorem bilinear_form_change_box_zero (s) : matrix_family_bilinear_form X.V (X.change_box_modulus s) = 0 := by
  classical
  have h := congrArg (fun x => isi_100 x ^ 2) (X.change_box_add_half s).1
  have hl : matrix_family_bilinear_form (X.change_box_modulus s) (X.change_box_modulus s) = has_line_deriv_at_pairing X X / 2 := by simpa using X.theta_transformation_refl.pairing_modulus_eq_ite s s
  simp only [norm_add_sq_1, gauss_valuation_smul, X.residue_model_values_eq (basis_add_smul_ne_zero s), matrix_family_bilinear_form_smul_right, mul_pow,
    vector_value_square_eq_twice] at h
  rw [pairing_self_eq_norm_sq, has_line_deriv_at_pairing, pairing_self_eq_norm_sq] at hl
  rw [matrix_family_pairing_comm]
  push_cast at h
  linarith
theorem projective_pairing_eq_square (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) X.V = isi_100 (X.f 0) ^ 2 := by
  have hV := X.compatible_vector_covector_pair.smul (1 / 2 : ℝ≥0)
  have hx := X.compatible_vector_covector_pair.weighted_matrix_condition_smul_1 (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1 (1 / 2 : ℝ≥0)
  have hz := X.compatible_vector_covector_pair.weighted_matrix_condition_smul_1 X.compatible_vector_covector_pair.weighted_matrix_condition_self (1 / 2 : ℝ≥0)
  rw [← (X.change_box_add_half s).1, matrix_family_pairing_comm, hV.pairing_box_add_of_opposite hx hz, bilinear_form_change_box_zero, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, vector_value_square_eq_twice]
  push_cast
  ring
theorem projective_pairing_f_zero (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) (X.f 2) = 0 := by
  refine X.theta_transformation_refl.pairing_eq_zero_of_independent (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • projective_line_vector_1 s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : projective_line_vector_1 s 2 = 0 := by cases s <;> simp [projective_line_vector_1, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [basis_add_smul_ne_zero s] using h, rfl⟩
theorem projective_pairing_h_zero (s) : matrix_family_bilinear_form (X.F (projective_line_vector_1 s)) (X.h 2) = 0 := by
  rw [X.theta_transformation_refl.theta_pairing_eq_ite (coordinate_functional_condition 2) (basis_add_smul_ne_zero s)]
  have hs : indexed_coordinate_functional p 2 (projective_line_vector_1 s) = 0 := by cases s <;> simp [projective_line_vector_1, coordinate_functional_apply_basis]
  simp [hs]

end PrimeMeasureOperators
end Ari_102.PrimeLocalAnalysis
