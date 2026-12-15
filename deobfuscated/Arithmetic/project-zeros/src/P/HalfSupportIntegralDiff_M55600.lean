module

public import P.FactorialMemPrimeOfLogNormBound_M65225

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
open Flat (half_support_integral)
variable {H : FinitelyIndexedTypes} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def weighted_product_le_of_bounds (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem weighted_product_bound_pos (R G : ℝ) : 0 < weighted_product_le_of_bounds R G := Real.exp_pos _

theorem half_support_integral_diff {Q : Type} [Fintype Q] (q : Q → double_block_equiv) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((half_support_integral (Sum.elim (fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) q) -
      half_support_integral fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) * Real.log (Fintype.card Bool) / G) ≤
      weighted_product_le_of_bounds R G := by
  have hV := half_support_integral_le (Sum.elim (fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) q) hh hR (by
    rintro (⟨v, wed_100⟩ | p)
    · simp only [smul_aeval_mem_of_integral, mem_insert, mem_singleton] at wed_100
      rcases wed_100 with rfl | rfl
      · exact .inl (by simpa [FinitelyIndexedTypes.exists_alg_closed_valuation_extension] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.half_support_integral_bound hh s
  rw [weighted_product_le_of_bounds, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def weighted_variable_family (P : WeightedIrreducibilityBounds H K') (Z : WeightedIrreducibilityBounds H K) (h s : ℝ) : FiniteVariableFamily :=
  ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s).reweight_variable .o fun x => (factorial_mem_prime_of_log_norm_bound P h (scaled_pair_sum (transfer_coordinates H K) Z h s .o x)).is_analytic_over_of_involution_preserving F

theorem node_factor_ne_zero {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) : ∀ m, (factorial_mem_prime_of_log_norm_bound P h m).T ≠ 0
  | false => trivial_parameter_ne_zero
  | true => hP

private theorem excess_nonneg (a : FiniteVariableFamily) : 0 ≤ FiniteVariableFamily.ex F G a := by
  unfold FiniteVariableFamily.ex; split_ifs <;> positivity

theorem configuration_weight_bound_1 {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) (Z : WeightedIrreducibilityBounds H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).ex F h s G ≤ (weighted_variable_family F P Z h s).ex F G * weighted_product_le_of_bounds R G := by
  have h1 : ((P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation (finite_variable_family_2 P Z h s) := FiniteVariableFamily.labelled_relation_extend _ _ _ _
  refine ((h1.trans (etale_labelled_configuration P Z h s).1).ex_le_exp_mul F hG).trans ?_
  refine (FiniteVariableFamily.fiber_family_bound F _ _ _ (scaled_pair_sum_condition (transfer_coordinates H K) Z h s) (v₀ := .o) (by simp [smul_aeval_mem_of_integral])
    (factorial_mem_prime_of_log_norm_bound P h) (node_factor_ne_zero hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (excess_nonneg F _))
  refine half_support_integral_diff _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [factorial_mem_prime_of_log_norm_bound, FinitelyIndexedTypes.exists_alg_closed_valuation_extension] using hR)
    | local_valuation_transfer_of_variable_family l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem extended_configuration_weight_bound {P : WeightedIrreducibilityBounds H K'} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0) (Z : WeightedIrreducibilityBounds H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (weighted_variable_family F P Z h s).ex F G ≤ (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).ex F h s G * weighted_product_le_of_bounds R G := by
  refine (FiniteVariableFamily.extension_le_substitution F ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s) .o (scaled_pair_sum (transfer_coordinates H K) Z h s .o) (factorial_mem_prime_of_log_norm_bound P h)
    (node_factor_ne_zero hP) hG).trans (((etale_labelled_configuration P Z h s).2.ex_le_exp_mul F hG).trans ?_)
  exact (FiniteVariableFamily.extension_cost_le F _ _ _ (scaled_pair_sum_condition (P.homogeneous_span_bound_of_nullstellensatz K) Z h s) (v₀ := .o) (by simp [smul_aeval_mem_of_integral]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (half_support_integral_diff _ hG hh hR fun l => .inl (hd l))
      (excess_nonneg F _))

theorem labelled_configuration_comparison {P : WeightedIrreducibilityBounds H K'} {P' : WeightedIrreducibilityBounds H K''} (wed_100 : (P.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F ≤ (P'.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F)
    (Z : WeightedIrreducibilityBounds H K) : (weighted_variable_family F P Z h s).labelled_configuration_relation (weighted_variable_family F P' Z h s) := by
  refine transfer_of_fiberwise_map id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (factorial_mem_prime_of_log_norm_bound P h b).is_analytic_over_of_involution_preserving F ≤ (factorial_mem_prime_of_log_norm_bound P' h b).is_analytic_over_of_involution_preserving F
    | false => le_rfl
    | true => wed_100
  simp only [weighted_variable_family, FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.reweight_variable, FiniteVariableFamily.reweight_variable_family, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem homogeneous_span_comparison {P : WeightedIrreducibilityBounds H K'} {P' : WeightedIrreducibilityBounds H K''} (hP : (P.finite_variable_family_of_weighted_bounds h h).T ≠ 0)
    (wed_100 : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (weighted_product_le_of_bounds R G ^ 2) (P.homogeneous_span_bound_of_nullstellensatz K) (P'.homogeneous_span_bound_of_nullstellensatz K) := by
  have hP' : (P'.finite_variable_family_of_weighted_bounds h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((FiniteVariableFamily.one_le_ex F h hP).trans_le wed_100).trans_eq (ite_eq_left e : FiniteVariableFamily.ex F h _ = 0))
  have hrv : (P.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F ≤ (P'.finite_variable_family_of_weighted_bounds h h).is_analytic_over_of_involution_preserving F := by
    rw [WeightedIrreducibilityBounds.ex, WeightedIrreducibilityBounds.ex] at wed_100
    simpa [FiniteVariableFamily.ex, hP, hP', div_le_div_iff_of_pos_right hh] using wed_100
  intro Z
  calc _ ≤ _ := configuration_weight_bound_1 F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((labelled_configuration_comparison F hrv Z).ex_le_exp_mul F hG).trans
      (extended_configuration_weight_bound F hP' Z hG hh.le hR hd)) (weighted_product_bound_pos R G).le
    _ = _ := by ring

end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1.WeightedIrreducibilityBounds
