module
public import P.ExistsPrescribedValuationValues_M35342
public import P.DerivationCharPowEqZero_M10417
public import P.PowPredAddDerivationNeZero_M02230
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : valuation_tuple_condition k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : PadicComplexValuation k F → F}
include hx hM

theorem scalar_values_pow_eq_of_eq (hα : α ∈ valuation_algebra_map k F) (hβ : β ∈ valuation_algebra_map k F)
    (h : ∀ f ∈ power_span_1 k x n, valuation_scalar_value k x (f • α) = valuation_scalar_value k x (f • β)) :
    ∀ f ∈ power_span_1 k x M, valuation_scalar_value k x (f • α ^ p) = valuation_scalar_value k x (f • β ^ p) := by
  intro f hf
  have hW : relative_derivation_at k x - (1 - (n : ℤ)) • relative_derivation_at k x = (n : ℤ) • relative_derivation_at k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨pair_eq_code_of_equality, hb⟩ := exists_constant_of_pairing_vanishes hx ((1 - (n : ℤ)) • relative_derivation_at k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ power_span_1 k x n := by
        show g ∈ galois_double_theta_translate _
        rw [← hW]
        exact hg
      rw [smul_sub, valuation_scalar_value_sub hx ((valuation_algebra_map k F).smul_mem g hα) ((valuation_algebra_map k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => pair_eq_code_of_equality with h_arg_12842
  have ten_101 : α ^ p = β ^ p + (fun _ => pair_eq_code_of_equality ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, h_arg_12842, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have polynomial_estimate_of_embedding_weights : f • b ^ p ∈ period_map_absolute_value_bound (relative_derivation_at k x) := by
    have hb' : b ^ p ∈ period_map_absolute_value_bound (((p : ℤ) * (1 - n)) • relative_derivation_at k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * relative_derivation_at k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * relative_derivation_at k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := smul_mem_sum_bound hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * pair_eq_code_of_equality ^ p) + f • b ^ p) := by
    rw [ten_101]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, valuation_scalar_add hx ((valuation_algebra_map k F).smul_mem f (pow_mem_valuation_algebra hβ p))
      (add_mem (constant_mem_valuation_algebra _) ⟨_, polynomial_estimate_of_embedding_weights⟩), valuation_scalar_add hx (constant_mem_valuation_algebra _) ⟨_, polynomial_estimate_of_embedding_weights⟩, valuation_scalar_const hx,
    valuation_scalar_value_eq_zero hx polynomial_estimate_of_embedding_weights, add_zero, add_zero]

theorem scalar_values_vanish_of_pow (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) (hn : 2 ≤ n) (hα : α ∈ valuation_algebra_map k F)
    (h : ∀ f ∈ power_span_1 k x M, valuation_scalar_value k x (f • α ^ p) = 0) :
    ∀ f ∈ power_span_1 k x n, valuation_scalar_value k x (f • α) = 0 := by
  intro f hf
  obtain ⟨exists_weighted_homogeneous_monic_relation, -⟩ := derivation_dimension_eq hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : relative_derivation_at k x - (1 - (M : ℤ)) • relative_derivation_at k x = (M : ℤ) • relative_derivation_at k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, h_loc_12741⟩ := exists_constant_of_pairing_vanishes hx ((1 - (M : ℤ)) • relative_derivation_at k x)
    (pow_mem_valuation_algebra hα p) (fun g hg => h g (by
      show g ∈ galois_double_theta_translate _
      rw [← hW]
      exact hg))
  have com_102 : ∀ P : PadicComplexValuation k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * relative_derivation_at k x P)) := by
    intro P
    have h1 := h_loc_12741 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (relative_derivation_at k x P) * hM'
  have hD : rat_func_derivation k x hh ∈ galois_double_theta_translate (((p : ℤ) * (1 - n) + 1) • relative_derivation_at k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := derivation_valuation_le_of_char hx P p (com_102 P)
    rw [map_sub, derivation_char_pow_eq_zero p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • relative_derivation_at k x).degree < 0 := by
    rw [map_zsmul, exists_weighted_homogeneous_monic_relation, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : rat_func_derivation k x hh = 0 := by
    rw [space_eq_bot_of_negative_degree hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := exists_pow_of_derivation_eq_zero p hx hD0
  have valuation_test_element : (α - fun _ => c) ∈ period_map_absolute_value_bound ((1 - (n : ℤ)) • relative_derivation_at k x) := by
    intro P
    have h1 := com_102 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have period_pairing_add_left_1 : f • (α - fun _ => c) ∈ period_map_absolute_value_bound (relative_derivation_at k x) := by
    have := smul_mem_sum_bound hf valuation_test_element
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, valuation_scalar_add hx ⟨_, period_pairing_add_left_1⟩ (constant_mem_valuation_algebra _), valuation_scalar_value_eq_zero hx period_pairing_add_left_1,
    valuation_scalar_const hx, add_zero]

end w_arith.scalar_extension_condition_1
