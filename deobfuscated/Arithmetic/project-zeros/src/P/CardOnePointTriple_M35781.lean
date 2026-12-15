module

public import P.ExistsResidueSpecialization_M07125

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem exists_two_other_projective_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem AdmissibleSubobjectAction.dist_action_eq {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) :
    dist (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = dist x y := (induced_map_isometry _ _).dist_eq x y

namespace EquivariantVectorCovectorFamily
variable {X Y : EquivariantVectorCovectorFamily a}
theorem box_action_formula (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (s) :
    a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (projective_line_vector_1 s)) ⊞₂ X.H (chart_action_reindex g (projective_functional s))) := by
  rw [chart_action_reindex, ← X.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s), ← X.dual_equivariant g _ (projective_point_condition_2 s)]
  simp only [change_box_modulus, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul, map_binary_sum]

theorem change_modulus_equivariant (s s' : OnePoint (ZMod p)) :
    ∃ g : residue_linear_subgroup p, ∀ X : EquivariantVectorCovectorFamily a, a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) = X.change_box_modulus s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_projective_points s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := residue_linear_subgroup.exists_projective_map_of_distinct_triples h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, wed_100⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [box_action_formula, change_box_modulus, wed_100, hf, X.map_smul_of_ne_zero r _ hr, X.h_smul r' _ hr', hs]⟩

theorem box_distance_independence (X Y : EquivariantVectorCovectorFamily a) (s s') :
    dist (X.change_box_modulus s) (Y.change_box_modulus s) = dist (X.change_box_modulus s') (Y.change_box_modulus s') := by
  obtain ⟨g, hg⟩ := change_modulus_equivariant (a := a) s s'
  rw [← hg X, ← hg Y, AdmissibleSubobjectAction.dist_action_eq]

theorem norm_sq_eq_add_of_orthogonal (X : EquivariantVectorCovectorFamily a) (s) : isi_100 (X.change_box_modulus s) ^ 2 = isi_100 (X.f 0) ^ 2 / 2 := by
  classical simpa [pairing_self_eq_norm_sq, has_line_deriv_at_pairing] using (theta_transformation_refl X).pairing_modulus_eq_ite s s

theorem equivariant_modulus_invariant (X : EquivariantVectorCovectorFamily a) (s s') : isi_100 (X.change_box_modulus s) = isi_100 (X.change_box_modulus s') := by
  rw [← pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal]

theorem theta_transformation_law.change_modulus_pairing_eq_half (h : theta_transformation_law X Y) (s) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus s) = has_line_deriv_at_pairing X Y / 2 := by
  classical simpa using h.pairing_modulus_eq_ite s s

theorem theta_transformation_law.bilinear_form_vanishes_on_box_change (h : theta_transformation_law X Y) (h0 : has_line_deriv_at_pairing X Y = 0) (s t) :
    matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = 0 := by classical simp [h.pairing_modulus_eq_ite s t, h0]

theorem vector_value_square_eq_twice (X : EquivariantVectorCovectorFamily a) : isi_100 X.V ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
  rw [V, norm_add_sq_1, X.residue_eq, X.residue_model_values_eq (exponent_ne_zero_1 1)]; ring

theorem box_modulus_pairings_vanish (X : EquivariantVectorCovectorFamily a) (s) : matrix_family_bilinear_form (X.change_box_modulus s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := norm_add_sq_1 (X.change_box_modulus s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.change_box_add_half s).1, X.residue_model_values_eq (basis_add_smul_ne_zero s), norm_sq_eq_add_of_orthogonal, gauss_valuation_smul, mul_pow, vector_value_square_eq_twice] at h
  push_cast at h; linarith

theorem dist_change_modulus_le (X Y : EquivariantVectorCovectorFamily a) (s) :
    dist (X.change_box_modulus s) (Y.change_box_modulus s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← AdmissibleSubobjectAction.dist_action_eq a (residue_elementary_transform p 0 1) (X.f 0), X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), Y.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0)]
    simp [residue_elementary_transform]
  have h := dist_translate_scaled_sum (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [box_distance_independence X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [MetricCone.dist_smul_smul]; push_cast; linarith

theorem action_change_box_modulus (ι : ℕ ↪ ℕ) :
    ∃ g : residue_linear_subgroup p, ∀ (X : EquivariantVectorCovectorFamily a) s, (X.exists_residue_specialization ι).change_box_modulus s = a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![e p (ι 0), e p (ι 1)] ![indexed_coordinate_functional p (ι 0), indexed_coordinate_functional p (ι 1)]
    (fun i => by fin_cases i <;> exact coordinate_functional_condition _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have wed_100 : g.1 (projective_line_vector_1 s) = rescale_invariant_form ι (projective_line_vector_1 s) := by
    cases s using OnePoint.rec <;> simp [projective_line_vector_1, hg]
  have hf : chart_action_reindex g (projective_functional s) = chart_condition_reindex ι (projective_functional s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (reindex_coordinate_functional ι 0).symm
    | coe c =>
      change c • chart_action_reindex g (indexed_coordinate_functional p 0) - chart_action_reindex g (indexed_coordinate_functional p 1) =
        c • chart_condition_reindex ι (indexed_coordinate_functional p 0) - chart_condition_reindex ι (indexed_coordinate_functional p 1)
      simp [hg]
  rw [box_action_formula, wed_100, hf]; rfl

end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
