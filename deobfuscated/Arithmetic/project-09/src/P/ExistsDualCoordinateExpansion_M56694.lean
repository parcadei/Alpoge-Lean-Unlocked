module

public import P.CardOnePointTriple_M35781
public import P.PartialAddInterchange_M65867

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X Y Z : EquivariantVectorCovectorFamily a}

theorem coe_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem projective_line_vector_zero : projective_line_vector_1 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem projective_line_vector_one : projective_line_vector_1 ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem projective_functional_one : projective_functional ((1 : ZMod p) : OnePoint (ZMod p)) = indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1 := by
  change (1 : ZMod p) • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1 = _
  rw [_root_.one_smul]
theorem projective_value_zero (X : EquivariantVectorCovectorFamily a) : X.H (projective_functional ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.h_smul _ _ (neg_ne_zero.2 one_ne_zero)]

theorem change_modulus_transport {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : residue_linear_subgroup p, ∀ X : EquivariantVectorCovectorFamily a,
      a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) = X.change_box_modulus s' ∧ a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus t) = X.change_box_modulus t' ∧ a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus u) = X.change_box_modulus u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := residue_linear_subgroup.exists_projective_map_of_distinct_triples h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : EquivariantVectorCovectorFamily a) c, a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus c) = X.change_box_modulus (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [box_action_formula, e, e', X.map_smul_of_ne_zero r _ hr, X.h_smul r' _ hr', change_box_modulus]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem shadow_map_add_pair (g : residue_linear_subgroup p) (x y : M.F) : a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y := map_binary_sum _ _ x y
theorem bilinear_form_invariant (g : residue_linear_subgroup p) (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y

theorem pairing_change_box_modulus (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = -has_line_deriv_at_pairing X Y / 2 := by
  classical
  rw [h.pairing_modulus_eq_ite, ite_eq_right hst]
theorem elimination_of_distinct_parameters (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) : HomogeneousEliminationData (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus s) :=
  (Y.compatible_pair_of_ne_1 hst).weighted_condition_iff_elimination.1 (h.change_modulus_compatibility hst).1
theorem theta_transform_change_modulus (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) : HomogeneousEliminationData (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus t) :=
  (Y.compatible_pair_of_ne_1 hst).weighted_condition_iff_elimination.1 (h.change_modulus_compatibility hst).2
theorem change_modulus_cancel (h : theta_transformation_law Z X) {s t} (hst : s ≠ t) : Z.change_box_modulus s ⊞₂ X.change_box_modulus t ⊞₂ X.change_box_modulus s = Z.change_box_modulus s :=
  HomogeneousEliminationData.presentation_support_restriction (X.compatible_pair_of_ne_1 hst.symm) (elimination_of_distinct_parameters h hst).symm
theorem change_modulus_pairing_formula (h : theta_transformation_law Z X) {s t} (hst : s ≠ t) :
    matrix_family_bilinear_form (Z.change_box_modulus s ⊞₂ X.change_box_modulus t) (X.change_box_modulus s) = (has_line_deriv_at_pairing Z X - has_line_deriv_at_pairing X X) / 2 := by
  rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite (X.compatible_pair_of_ne_1 hst.symm) (elimination_of_distinct_parameters h hst).symm (elimination_of_distinct_parameters X.theta_transformation_refl hst).symm,
    pairing_change_box_modulus X.theta_transformation_refl hst, matrix_family_pairing_comm, h.change_modulus_pairing_eq_half]
  ring

def equivariant_family_relation (Z X : EquivariantVectorCovectorFamily a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.change_box_modulus s ⊞₂ X.change_box_modulus t = Z.change_box_modulus s ⊞₂ X.change_box_modulus u

theorem change_modulus_sum_identity (h : theta_transformation_law Z X) {s t u} (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u)
    (hN : -matrix_family_bilinear_form (X.change_box_modulus u) (Z.change_box_modulus s ⊞₂ X.change_box_modulus t) ≤ (has_line_deriv_at_pairing Z X - has_line_deriv_at_pairing X X) / 2) :
    Z.change_box_modulus s ⊞₂ X.change_box_modulus t = Z.change_box_modulus s ⊞₂ X.change_box_modulus u := by
  have adj_100 := X.compatible_pair_of_ne_1 finite_family_of_valuation_bound
  refine adj_100.presentation_support_restriction ((adj_100.filtration_split_iff _).2 (le_antisymm (adj_100.bilinear_le_adjoint_transform _) ?_))
    (adj_100.weighted_matrix_condition_add_2 (h.change_modulus_compatibility finite_family_of_valuation_bound).1 adj_100.weighted_matrix_self) ?_
  · rw [change_modulus_pairing_formula h hst, matrix_family_pairing_comm]
    linarith
  · rw [change_modulus_cancel h hst, change_modulus_cancel h finite_family_of_valuation_bound]

theorem equivariant_family_relation.exists_dual_coordinate_expansion (h : equivariant_family_relation Z X) : equivariant_family_relation Z.exists_dual_coordinate_expansion X.exists_dual_coordinate_expansion := by
  obtain ⟨γ, hγ⟩ := exists_general_linear_box_action (K := K) (p := p)
  intro s t u hst finite_family_of_valuation_bound
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne finite_family_of_valuation_bound)

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
