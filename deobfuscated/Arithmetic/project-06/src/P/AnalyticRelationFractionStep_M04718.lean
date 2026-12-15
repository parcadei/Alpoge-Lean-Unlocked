import P.ModularBasisMatrixCondition_M55909

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1 MetricCone

namespace cone_error_bound
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

omit [Fintype σ] in
theorem eliminant_insert {β : σ} {T : Finset σ} (h : β ∉ T) : exists_bounded_eliminant_of_invariant_family (insert β T) = Pi.single β 1 + exists_bounded_eliminant_of_invariant_family T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [exists_bounded_eliminant_of_invariant_family, e, h]
  · simp [exists_bounded_eliminant_of_invariant_family, e]

omit [Fintype σ] in
theorem bounded_eliminant_empty : exists_bounded_eliminant_of_invariant_family (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [exists_bounded_eliminant_of_invariant_family]

theorem analytic_relation_fraction_zero (d : ModularDivisibilityData ζ κ j E) : analytic_relation_fraction ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (shear_residue_pairs 0 E) 0 (paired_coordinate_weights n j 0 0) (d.uniformization_shear_2 0)
  have w : paired_coordinate_weights n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [paired_coordinate_weights]
  simp only [zero_smul, MetricCone.nnreal_zero_smul] at h
  change ζ (shear_residue_pairs 0 E) (paired_coordinate_weights n j 0 0) = 0
  rw [w]
  exact h

theorem analytic_relation_fraction_step (d : ModularDivisibilityData ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family (insert β T)) 0 = (d.ranked_value_space_of_polynomial_relations β 0).up ⊞₂ analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0 := by
  have single := d.fraction_single_eval 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.analytic_relation_fraction_add, eliminant_insert h, add_zero]

theorem matrix_norm_scaling_zero {K : Type} [Field K] {M : Fin_101.{0} K} (φ : Moc_101 M) : MatrixNormScaling φ 0 0 0 := fun a => by
  rw [sub_zero, Mri_100.zero_step]
  split_ifs
  · exact le_top
  · exact (int_102.Sub.transform_submodule_bot φ).le

theorem matrix_norm_scaling_ordered_product (d : ModularDivisibilityData ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D c)
    (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : MatrixNormScaling ((u β).U (ξ β)).1 (d.ranked_value_space_of_polynomial_relations β 0).up y ε) :
    MatrixNormScaling (ordered_product fun β => ((u β).U (ξ β)).1) (d.ranked_value_space_of_polynomial_relations β 0).up y ε := by
  set f : σ → Moc_101 W.M := fun β => ((u β).U (ξ β)).1
  have adjoint_commutator_estimate : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).smooth_second_derivative (d.ranked_value_spaces_compatible ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : ordered_product f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [ordered_product, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => adjoint_commutator_estimate a b))
  have trace_span_of_paired_scalars : ∀ a, PrimeLocalAnalysis.Stab ((Finset.univ.toList.erase β).map f).prod ((d.ranked_value_space_of_polynomial_relations β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => PrimeLocalAnalysis.Stab φ _) (fun _ _ h h' => h.mul h') (PrimeLocalAnalysis.Stab.tendsto_of_flat_valuation_transfer _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stabilizer_of_filtration_compatible (ξ β') fun z => (d.ranked_value_spaces_compatible ne z 0).1 a
  rw [split]
  simpa using h.mul (MatrixNormScaling.matrix_norm_scaling_refl trace_span_of_paired_scalars)

end cone_error_bound

open cone_error_bound in
theorem cone_error_estimate : cone_error_bound := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε h_arg_2394 h_arg_7875 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [bounded_eliminant_empty, analytic_relation_fraction_zero d, h_arg_2394, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact matrix_norm_scaling_zero _
  | insert β T hβ ih =>
    rw [analytic_relation_fraction_step d hβ, h_arg_7875 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((matrix_norm_scaling_ordered_product d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
