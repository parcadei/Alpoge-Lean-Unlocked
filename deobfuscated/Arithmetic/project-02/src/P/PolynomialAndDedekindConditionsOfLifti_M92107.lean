import P.NumberFieldValuationStatement_M80989
import P.ModelLiftingPrinciples_M15821
import P.PadicComplexValuationPartialDeriv_M04449
import P.LogAbsDiscriminantNonneg_M29900
import P.TransferOfSurjectiveReindexing_M00590

namespace w_arith.EffectiveForm_1

open Module NumberField SmoothCurve_1

theorem dedekind_degree_bound_of_effective_growth {A : ℕ → ℕ} (h : effective_growth_condition A) : bounded_irreducible_curve_presentation A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, minimal_relation_of_independent_eval, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, minimal_relation_of_independent_eval, ⟨top, minimal_relation_of_independent_eval.ne_zero, zero, le⟩, le_trans ?_ (combine_iterate_bounds S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [AbcStatement_1.ht, ← Finset.sum_div, scalar_extension_condition_1.prime_set_weight] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computable_shifted_ack : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end w_arith.EffectiveForm_1

namespace w_arith.ValuedFieldExtensions_5

open SmoothCenterResolutionWithNormalizedGap

theorem polynomial_system_ideal_conditions : residue_model_polynomial_vector_condition ∧ computable_curve_residue_degree_bounds ∧ computable_log_norm_sum_bound :=
  EffectiveForm_1.model_lifting_principles_1.polynomial_and_dedekind_conditions_of_lifting EffectiveForm_1.growth_duality_hypotheses_of_size_bounds scheme_absolute_value_data change (EquivariantVectorCovectorFamily.geometric_valuation_extension exists_marked_curve_family.2.2.1 exists_marked_curve_family.2.2.2.1 exists_marked_curve_family.2.2.2.2) arithmetic_ideal_condition_of_centered_valuation
    respects_degree_bound.valued_field_transfer ((EffectiveForm_1.dedekind_degree_bound_of_effective_growth SmoothCurve_1.effective_growth_ack_add_five).effective_polynomial_bound_of_computable EffectiveForm_1.computable_shifted_ack) _ ExtensionMatrices.uniform_bound_of_galois_measure.1
    ExtensionMatrices.uniform_bound_of_galois_measure.2.1

theorem polynomial_and_dedekind_conditions_of_lifting : residue_model_polynomial_vector_condition := polynomial_system_ideal_conditions.1

theorem ideal_condition_holds_1 : computable_curve_residue_degree_bounds := polynomial_system_ideal_conditions.2.1

theorem dedekind_extension_condition_holds_9 : computable_log_norm_sum_bound := polynomial_system_ideal_conditions.2.2

end w_arith.ValuedFieldExtensions_5
