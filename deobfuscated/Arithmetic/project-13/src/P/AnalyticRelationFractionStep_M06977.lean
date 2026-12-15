import P.ModularBasisMatrixCondition_M55909
import P.MonomialSmulMemGeneratedDegree_M13836
import P.ProjectionFixedOnRange_M50209

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1 MetricCone
open Fin_101 int_102 Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem eliminant_insert {β : σ} {T : Finset σ} (h : β ∉ T) : exists_bounded_eliminant_of_invariant_family (insert β T) = Pi.single β 1 + exists_bounded_eliminant_of_invariant_family T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [exists_bounded_eliminant_of_invariant_family, e, h]
  · simp [exists_bounded_eliminant_of_invariant_family, e]

private theorem analytic_relation_fraction_step (d : ModularDivisibilityData ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family (insert β T)) 0 = (d.ranked_value_space_of_polynomial_relations β (z β)).up ⊞₂ analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0 := by
  rw [← d.fraction_single_eval, ← d.analytic_relation_fraction_add, eliminant_insert h, add_zero]

private theorem relation_fraction_congr (d : ModularDivisibilityData ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0 = analytic_relation_fraction ζ j E z' (exists_bounded_eliminant_of_invariant_family T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.exists_base_coordinates_of_galois_stable_line z fun _ => le_rfl).trans (d.exists_base_coordinates_of_galois_stable_line z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [analytic_relation_fraction_step d z hβ, analytic_relation_fraction_step d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem descent_of_distinct_indices (d : ModularDivisibilityData ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').up ∧ (d.ranked_value_space_of_polynomial_relations β w).weighted_witt_matrix_condition (d.ranked_value_space_of_polynomial_relations β' w').exi_145 := d.ranked_value_spaces_compatible h w w'

section Product
variable {d : ModularDivisibilityData ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D c)

private def lift_unit (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) : (Moc_101 W.M)ˣ :=
  unit_over_family (descent_of_distinct_indices d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem witt_product_fst_eq_ordered_product (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) :
    (lift_unit u ξ).1 = ordered_product fun β => ((u β).U (ξ β)).1 := rfl

private theorem inverse_eq_ordered_product (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) :
    (lift_unit u ξ)⁻¹.1 = ordered_product fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem modular_action_zero_eq_one : lift_unit u 0 = 1 :=
  Units.ext (by simp only [witt_product_fst_eq_ordered_product, Pi.zero_apply, WittUnitExpansion.U_zero]; exact ordered_product_one)

private theorem prime_subset_of_ranked_relations {f : σ → WittVector p (preserves_product_and_polynomial p) → Moc_101 W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → Moc_101 W.M}
    (hf : ∀ β ξ, Over (d.ranked_value_space_of_polynomial_relations β) (f β ξ)) (transfer_invariant_valuation_predicate : ∀ β, GradedWittAction (d.ranked_value_space_of_polynomial_relations β 0) D (f β) (co β)) :
    d.exists_iterate_stable_prime_subset.endomorphism_degree_condition D fun ξ => ordered_product fun β => f β (ξ β) := fun k k' => by
  have cell := d.exists_iterate_stable_prime_subset.level_set_projection_formula d.cone_condition.tail_cell_eq_step d.cone_condition.cell_neg_ge_eq_step D
  have pr : ∀ (k : σ → ℤ) β, Over (d.ranked_value_space_of_polynomial_relations β) ((d.ranked_value_space_of_polynomial_relations β 0).thi_100 p D (k β)) := fun _ _ => .fif_100 0 _
  obtain ⟨x, wt, val⟩ := generated_degree_bound_list_prod (fun β => (transfer_invariant_valuation_predicate β).frame_conjugation_bound (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, ordered_product_mul (descent_of_distinct_indices d) (pr k') fun β => hf β _,
      ordered_product_mul (descent_of_distinct_indices d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem witt_product_stabilizes {S : W.M.Sub Unit} (h : ∀ β w, (d.ranked_value_space_of_polynomial_relations β w).filtration_pair_compatible_1 S)
    (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) : Stab (lift_unit u ξ).1 S :=
  stabilizes_list_prod (fun β => (u β).stabilizer_of_filtration_compatible _ (h β)) _

private theorem modular_action_preserves_parameter_preimage (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (lift_unit u ξ).1 (d.exists_iterate_stable_prime_subset.e (elliptic_quotient_parameter ⁻¹' F)) :=
  d.exists_iterate_stable_prime_subset.commute_projection_of_stabilizes_compl (measurable_quotient_parameter hF) (witt_product_stabilizes u (fun β w => d.filtration_compatible_cell β w hF) ξ)
    (witt_product_stabilizes u (fun β w => d.filtration_compatible_cell β w hF.compl) ξ)

private theorem threshold_cell_invariant_under_modular_action (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).transform_submodule (lift_unit u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cone_condition.cell_upper_tail_eq_step, ← d.relation_fraction_single 0]
  exact eq_of_le_of_rank_ge (witt_product_stabilizes u (fun β' w => d.local_affine_relation β' w 0 rfl a) ξ) (eventually_bounded_unit_ratio _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem ranked_polynomial_value_space_bound (ξ ε : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) (β : σ) :
    MatrixNormScaling ((lift_unit u ε)⁻¹ * (lift_unit u ξ)⁻¹ * lift_unit u (ξ + ε)).1 (d.ranked_value_space_of_polynomial_relations β 0).up (d.ranked_value_space_of_polynomial_relations β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : PolynomialElimination_2.WittCoordinateLift p σ (preserves_product_and_polynomial p)) β, Over (d.ranked_value_space_of_polynomial_relations β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).exi_104
  rw [Units.val_mul, Units.val_mul, inverse_eq_ordered_product, inverse_eq_ordered_product, witt_product_fst_eq_ordered_product,
    ordered_product_mul (descent_of_distinct_indices d) (inv ε) (inv ξ),
    ordered_product_mul (descent_of_distinct_indices d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine matrix_norm_scaling_list_prod_1 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (square_bounds_iff_scaling.1 ((u β').automorphy_factor_action (ξ β') (ε β'))).1
  · have local_derivation_defect_le := fun a w => (d.ranked_value_spaces_compatible h w 0).1 a
    refine (MatrixNormScaling.matrix_norm_scaling_refl fun a => ?_).mono (by positivity)
    exact (((u β').inverse_stabilizes_filtration _ (local_derivation_defect_le a)).mul ((u β').inverse_stabilizes_filtration _ (local_derivation_defect_le a))).mul ((u β').stabilizer_of_filtration_compatible _ (local_derivation_defect_le a))

private theorem analytic_relation_single_coordinate_bound {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : MatrixNormScaling ((u β).U (z' β)).1 (analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0) (analytic_relation_fraction ζ j E z' (exists_bounded_eliminant_of_invariant_family T) 0) (c / (p : ℝ) ^ D) := by
  have com_108 : ∀ T : Finset σ, β ∉ T → MatrixNormScaling ((u β).U (z' β)).1 (analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0) (analytic_relation_fraction ζ j E z' (exists_bounded_eliminant_of_invariant_family T) 0) 0 :=
    fun T hT => by
    rw [relation_fraction_congr d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .matrix_norm_scaling_refl fun a => (u β).stabilizer_of_filtration_compatible _ fun w => d.local_affine_relation β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, analytic_relation_fraction_step d z (T.notMem_erase β), analytic_relation_fraction_step d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (square_bounds_iff_scaling.1 ((u β).pt (z' β))).1.box (com_108 _ (T.notMem_erase β))
  · exact (com_108 T hβ).mono (by positivity)

private theorem matrix_norm_scaling_list_prod (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    MatrixNormScaling (l.map fun β => ((u β).U (z β)).1).prod (analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0)
      (analytic_relation_fraction ζ j E (fun β => if β ∈ l then z β else 0) (exists_bounded_eliminant_of_invariant_family T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using MatrixNormScaling.matrix_norm_scaling_refl fun a => Stab.tendsto_of_flat_valuation_transfer ((analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := analytic_relation_single_coordinate_bound u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem fraction_evaluation_rank_bound (z : σ → ℤ) (T : Finset σ) :
    MatrixNormScaling (lift_unit u (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)).1 (analytic_relation_fraction ζ j E 0 (exists_bounded_eliminant_of_invariant_family T) 0)
      (analytic_relation_fraction ζ j E z (exists_bounded_eliminant_of_invariant_family T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := matrix_norm_scaling_list_prod u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem prime_modular_condition : prime_residue_lifting_condition := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := lift_unit u
            zero := modular_action_zero_eq_one u
            poly := prime_subset_of_ranked_relations (fun β => (u β).over) fun β => (u β).eventually_filtration_succ_eq
            uniform_fiber_lower_bound := prime_subset_of_ranked_relations (fun β ξ => ((u β).over ξ).exi_104) fun β => (u β).inverse_witt_action
            measurable_family_eq := fun ξ _ => modular_action_preserves_parameter_preimage u ξ
            residue_bound_eq := threshold_cell_invariant_under_modular_action u
            automorphy_factor_action := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ fraction_evaluation_rank_bound u hc z T a }, fun ξ => witt_product_fst_eq_ordered_product u ξ⟩
  rw [const]
  exact (congrArg _ (d.cone_condition.tail_cell_eq_step β a)).trans_le
    ((ranked_polynomial_value_space_bound u hc ξ ε β a).trans_eq (d.cone_condition.tail_cell_eq_step β _).symm)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
