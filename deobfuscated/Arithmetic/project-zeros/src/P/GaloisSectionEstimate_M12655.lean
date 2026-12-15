module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

theorem galois_section_estimate (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (hx : 1 ≤ GeneratedFunctionAlgebra.x) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, R.S k.1 τ u = R.galois_basis_weight b τ u := by
  classical
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have h_le_2389 : GeneratedFunctionAlgebra.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have eq_zero_of_rat_mul_integral : 0 < R.exists_integral_tuple_of_valuation_bound := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    exact div_pos hη (by exact_mod_cast R.initial_bound_pos_1)
  have hf1 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by
    unfold AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    have := R.eta_div_le
    have h1 : GeneratedFunctionAlgebra.η * GeneratedFunctionAlgebra.x ^ (-6 : ℝ) ≤ GeneratedFunctionAlgebra.η := mul_le_of_le_one_right hη.le h_le_2389
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have hL : 0 ≤ R.section_induced_morphism := by
    unfold AuxiliaryParameterBounds.section_induced_morphism
    exact Real.log_nonneg (by exact_mod_cast R.base_prime.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.differential_coordinate_index k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [AuxiliaryParameterBounds.galois_basis_weight, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b <;> simp [h, AuxiliaryParameterBounds.differential_coordinate_index, AuxiliaryParameterBounds.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [AuxiliaryParameterBounds.differential_coordinate_index, hb'])
      (by simp)]
    simp only [AuxiliaryParameterBounds.differential_coordinate_index, AuxiliaryParameterBounds.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) i τ u) R.exists_denominator_dual_derivation_basis]
    exact localized_piece_eq_profile eq_zero_of_rat_mul_integral hf1 hL τ u

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
