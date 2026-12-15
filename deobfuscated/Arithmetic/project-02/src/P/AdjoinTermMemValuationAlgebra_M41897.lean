module
public import P.SmulLocalDerivative_M12131

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (k) in
def local_parameter_term (x : F) (n : ℕ) (t γ : F) (i : ℕ) : PadicComplexValuation k F → F :=
  local_derivative t (-(γ * (t ^ (i + 1))⁻¹ * rat_func_derivation k x t * (rat_func_derivation k x t ^ n)⁻¹))

theorem adjoin_term_mem_valuation_algebra (x : F) (n : ℕ) (t γ : F) (i : ℕ) : local_parameter_term k x n t γ i ∈ valuation_algebra_map k F := by
  exact local_derivative_mem_valuation_algebra t _

theorem valuation_scalar_trace_coefficient {x t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * rat_func_derivation k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    valuation_scalar_value k x (h • local_parameter_term k x n t γ i) = Q.coeff i := by
  have hD : rat_func_derivation k x t ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 ht
  have trace_bound_of_entry_bounds : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * rat_func_derivation k x t * (rat_func_derivation k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * rat_func_derivation k x t := by
    rw [hh]
    field_simp
  rw [local_parameter_term, smul_local_derivative, e, local_derivative_value_eq_neg_coeff hx ht trace_bound_of_entry_bounds, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem valuation_scalar_frobenius_trace {x t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * rat_func_derivation k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    valuation_scalar_value k x (h • local_parameter_term k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : rat_func_derivation k x t ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have trace_bound_of_entry_bounds : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have h_loc_17611 : rat_func_derivation k x t ^ M * rat_func_derivation k x t ^ p = rat_func_derivation k x t ^ (p * n) * rat_func_derivation k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * rat_func_derivation k x t * (rat_func_derivation k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * rat_func_derivation k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (rat_func_derivation k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have h_exists_127 : rat_func_derivation k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * h_loc_17611
  rw [local_parameter_term, local_derivative_pow _ _ hp, smul_local_derivative, e, local_derivative_value_eq_neg_coeff hx ht trace_bound_of_entry_bounds, coeff_neg, neg_neg]

theorem valuation_scalar_sum {x : F} (hx : valuation_tuple_condition k x) {ι : Type} [Fintype ι]
    {α : ι → PadicComplexValuation k F → F} (hα : ∀ l, α l ∈ valuation_algebra_map k F) (c : ι → k) (h : F) :
    valuation_scalar_value k x (h • ∑ l, c l • α l) = ∑ l, c l * valuation_scalar_value k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ valuation_algebra_map k F := fun l _ =>
    smul_mem_valuation_algebra ((valuation_algebra_map k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [valuation_scalar_value_sum hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => valuation_scalar_smul hx ((valuation_algebra_map k F).smul_mem h (hα l)) (c l)

theorem valuation_scalar_frobenius_sum {x : F} (hx : valuation_tuple_condition k x) {ι : Type} [Fintype ι]
    {α : ι → PadicComplexValuation k F → F} (hα : ∀ l, α l ∈ valuation_algebra_map k F) (c : ι → k) (h : F) :
    valuation_scalar_value k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * valuation_scalar_value k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact valuation_scalar_sum hx (fun l => pow_mem_valuation_algebra (hα l) p) _ h

end w_arith.scalar_extension_condition_1
