module

public import P.FactorialMemPrimeOfLogNormBound_M65225

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
open Flat (half_support_integral)
variable {H : FinitelyIndexedTypes} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def weighted_product_le_of_bounds (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem weighted_product_bound_pos (R G : ℝ) : 0 < weighted_product_le_of_bounds R G := Real.exp_pos _

theorem half_support_integral_diff {Q : Type} [Fintype Q] (q : Q → double_block_equiv) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((half_support_integral (Sum.elim (fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) q) - half_support_integral fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) *
      Real.log (Fintype.card Bool) / G) ≤ weighted_product_le_of_bounds R G := by
  have h1 : half_support_integral (Sum.elim (fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) q) ≤ h + Real.pi * R := by
    refine half_support_integral_le _ hh hR ?_
    rintro (⟨v, wed_100⟩ | p)
    · simp only [smul_aeval_mem_of_integral, mem_insert, mem_singleton] at wed_100
      rcases wed_100 with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.half_support_integral_bound hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [weighted_product_le_of_bounds, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def weighted_variable_family (P : WeightedIrreducibilityBounds H K') (Z : WeightedIrreducibilityBounds H K) (h s : ℝ) : FiniteVariableFamily :=
  ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s).reweight_variable .o fun x => (factorial_mem_prime_of_log_norm_bound P h (scaled_pair_sum (transfer_coordinates H K) Z h s .o x)).is_analytic_over_of_involution_preserving F

theorem node_factor_ne_zero {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) : ∀ m, (factorial_mem_prime_of_log_norm_bound P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [trivial_parameter_ne_zero, hP]

theorem configuration_weight_bound_1 {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) (Z : WeightedIrreducibilityBounds H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).ex F h s G ≤ (weighted_variable_family F P Z h s).ex F G * weighted_product_le_of_bounds R G := by
  have h1 := ((FiniteVariableFamily.labelled_relation_extend ((P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).finite_variable_family_of_weighted_bounds h s) .o (scaled_pair_sum (P.homogeneous_span_bound_of_nullstellensatz K) Z h s .o) H.d).trans
    (etale_labelled_configuration P Z h s).1).ex_le_exp_mul F hG
  have h2 := FiniteVariableFamily.fiber_family_bound F ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s) (smul_aeval_mem_of_integral H.L) (scaled_pair_sum (transfer_coordinates H K) Z h s) (scaled_pair_sum_condition _ _ h s) origin_mem_marked_labels
    (factorial_mem_prime_of_log_norm_bound P h) (node_factor_ne_zero hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (half_support_integral_diff _ hG hh hR ?_) (FiniteVariableFamily.ex_nonneg F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem extended_configuration_weight_bound {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) (Z : WeightedIrreducibilityBounds H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (weighted_variable_family F P Z h s).ex F G ≤ (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).ex F h s G * weighted_product_le_of_bounds R G := by
  have h1 := FiniteVariableFamily.extension_le_substitution F ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s) .o (scaled_pair_sum (transfer_coordinates H K) Z h s .o) (factorial_mem_prime_of_log_norm_bound P h) (node_factor_ne_zero hP) hG
  have h2 := FiniteVariableFamily.extension_cost_le F ((P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).finite_variable_family_of_weighted_bounds h s) (smul_aeval_mem_of_integral H.L) (scaled_pair_sum (P.homogeneous_span_bound_of_nullstellensatz K) Z h s) (scaled_pair_sum_condition _ _ h s) origin_mem_marked_labels H.d hG
  exact h1.trans (((etale_labelled_configuration P Z h s).2.ex_le_exp_mul F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (half_support_integral_diff _ hG hh hR fun l => .inl (hd l)) (FiniteVariableFamily.ex_nonneg F _ _))))

theorem labelled_configuration_comparison {P : WeightedIrreducibilityBounds H K'} {P' : WeightedIrreducibilityBounds H K''} (wed_100 : (P.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F ≤ (P'.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F) (Z : WeightedIrreducibilityBounds H K) :
    (weighted_variable_family F P Z h s).labelled_configuration_relation (weighted_variable_family F P' Z h s) := by
  refine transfer_of_fiberwise_map id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => weight_reweight_variable ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
  rcases a with a | a
  exacts [wed_100, le_rfl]

theorem homogeneous_span_comparison {P : WeightedIrreducibilityBounds H K'} {P' : WeightedIrreducibilityBounds H K''} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) (wed_100 : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (weighted_product_le_of_bounds R G ^ 2) (P.homogeneous_span_bound_of_nullstellensatz K) (P'.homogeneous_span_bound_of_nullstellensatz K) := by
  intro Z
  have hP' : (P'.finite_variable_family_of_weighted_bounds h h).T ≠ 0 := fun h0 => (FiniteVariableFamily.one_le_ex F h hP).not_ge (wed_100.trans_eq (ite_eq_left h0))
  have hv' : (P.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F ≤ (P'.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F := by
    rwa [ex, ex, FiniteVariableFamily.ex, FiniteVariableFamily.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at wed_100
  have h1 := configuration_weight_bound_1 F (s := s) hP Z hG hh.le hR hd
  have h2 := ((labelled_configuration_comparison F (s := s) hv' Z).ex_le_exp_mul F hG).trans (extended_configuration_weight_bound F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (weighted_product_bound_pos R G).le).trans_eq ?_)
  ring

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
