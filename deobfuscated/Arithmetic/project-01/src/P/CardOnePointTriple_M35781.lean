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
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem exists_two_other_projective_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_one_point_triple]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem AdmissibleSubobjectAction.dist_action_eq {G : Type} [Group G] (a : AdmissibleSubobjectAction G M) (g : G) (x y : M.F) :
    dist (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = dist x y := (induced_map_isometry _ _).dist_eq x y

namespace EquivariantVectorCovectorFamily
variable {X Y : EquivariantVectorCovectorFamily a}
theorem box_action_formula (X : EquivariantVectorCovectorFamily a) (g : residue_linear_subgroup p) (s) :
    a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (projective_line_vector_1 s)) ⊞₂ X.H (chart_action_reindex g (projective_functional s))) := by
  rw [← X.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s), ← X.dual_equivariant g _ (projective_point_condition_2 s), change_box_modulus, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_cone_smul, map_binary_sum]
  rfl
theorem change_modulus_equivariant (s s' : OnePoint (ZMod p)) :
    ∃ g : residue_linear_subgroup p, ∀ X : EquivariantVectorCovectorFamily a, a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) = X.change_box_modulus s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_projective_points s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := residue_linear_subgroup.exists_projective_map_of_distinct_triples h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [box_action_formula, e, e', X.map_smul_of_ne_zero r _ hr, X.h_smul r' _ hr', hs, change_box_modulus]⟩
theorem box_distance_independence (X Y : EquivariantVectorCovectorFamily a) (s s') : dist (X.change_box_modulus s) (Y.change_box_modulus s) = dist (X.change_box_modulus s') (Y.change_box_modulus s') := by
  obtain ⟨g, h⟩ := change_modulus_equivariant (a := a) s s'
  rw [← h, ← h, AdmissibleSubobjectAction.dist_action_eq]
theorem norm_sq_eq_add_of_orthogonal (X : EquivariantVectorCovectorFamily a) (s) : isi_100 (X.change_box_modulus s) ^ 2 = isi_100 (X.f 0) ^ 2 / 2 := by
  classical
  rw [← pairing_self_eq_norm_sq, X.theta_transformation_refl.pairing_modulus_eq_ite, ite_eq_left rfl, has_line_deriv_at_pairing, pairing_self_eq_norm_sq]
theorem equivariant_modulus_invariant (X : EquivariantVectorCovectorFamily a) (s s') : isi_100 (X.change_box_modulus s) = isi_100 (X.change_box_modulus s') :=
  (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal])
theorem theta_transformation_law.change_modulus_pairing_eq_half (h : theta_transformation_law X Y) (s) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus s) = has_line_deriv_at_pairing X Y / 2 := by
  classical
  rw [h.pairing_modulus_eq_ite, ite_eq_left rfl]
theorem theta_transformation_law.bilinear_form_vanishes_on_box_change (h : theta_transformation_law X Y) (h0 : has_line_deriv_at_pairing X Y = 0) (s t) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = 0 := by
  classical
  rw [h.pairing_modulus_eq_ite, h0]
  simp
theorem vector_value_square_eq_twice (X : EquivariantVectorCovectorFamily a) : isi_100 X.V ^ 2 = 2 * isi_100 (X.f 0) ^ 2 := by
  rw [V, norm_add_sq_1, X.residue_eq, X.residue_model_values_eq (exponent_ne_zero_1 1)]
  ring
theorem box_modulus_pairings_vanish (X : EquivariantVectorCovectorFamily a) (s) : matrix_family_bilinear_form (X.change_box_modulus s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := norm_add_sq_1 (X.change_box_modulus s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.change_box_add_half s).1, X.residue_model_values_eq (basis_add_smul_ne_zero s), norm_sq_eq_add_of_orthogonal, gauss_valuation_smul, mul_pow, vector_value_square_eq_twice] at h
  push_cast at h
  linarith
theorem dist_change_modulus_le (X Y : EquivariantVectorCovectorFamily a) (s) :
    dist (X.change_box_modulus s) (Y.change_box_modulus s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (residue_elementary_transform p 0 1).1 (e p 0) = e p 1 := by simp [residue_elementary_transform]
    rw [f, f, ← e, ← X.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), ← Y.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), AdmissibleSubobjectAction.dist_action_eq]
  have h₂ := dist_translate_scaled_sum (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [box_distance_independence X Y s OnePoint.infty, change_box_modulus, change_box_modulus, MetricCone.dist_smul_smul]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem action_change_box_modulus (ι : ℕ ↪ ℕ) : ∃ g : residue_linear_subgroup p, ∀ (X : EquivariantVectorCovectorFamily a) s, (X.exists_residue_specialization ι).change_box_modulus s = a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (p := p) (n := 2) (fun i => e p (ι i)) (fun i => indexed_coordinate_functional p (ι i))
    (fun i => coordinate_functional_condition _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have wed_100 : ∀ s, g.1 (projective_line_vector_1 s) = rescale_invariant_form ι (projective_line_vector_1 s) := by
    rintro (_ | s)
    · exact h₁.1.trans (reindex_basis ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = rescale_invariant_form ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, reindex_basis, reindex_basis]
  have hφ : ∀ s, chart_action_reindex g (projective_functional s) = chart_condition_reindex ι (projective_functional s) := by
    rintro (_ | s)
    · exact h₀.2.trans (reindex_coordinate_functional ι 0).symm
    · change chart_action_reindex g (s • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) = chart_condition_reindex ι (s • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1)
      rw [← reindex_coordinate_functional] at h₀ h₁
      rw [chart_action_reindex, chart_condition_reindex, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [box_action_formula, wed_100, hφ]; rfl⟩
end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
