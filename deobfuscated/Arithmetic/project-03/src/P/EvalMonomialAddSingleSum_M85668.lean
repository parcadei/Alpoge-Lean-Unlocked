module
public import P.FiberExponent_M56050
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
namespace w_arith.AbelianHeights_1.Dual.DifferentialCoordinateSystem
open MvPolynomial

namespace is_polynomial_substitution

variable {ι B : Type} [Fintype ι] [Fintype B] [DecidableEq B]

theorem prod_pow_group_by_fibre {M : Type} [CommMonoid M] (β : ι → B) (f : B → M) (m : ι →₀ ℕ) :
    ∏ i, f (β i) ^ m i = ∏ b, f b ^ fiber_exponent β b m := by
  rw [← Finset.prod_fiberwise Finset.univ β (fun i => f (β i) ^ m i)]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [fiber_exponent, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

theorem eval_monomial_add_single_sum {R K : Type} [CommRing R] [Field K] [Algebra R K] (o : B → ι)
    (k : B → ℕ) (z : ι → K) (m : ι →₀ ℕ) (c : R) :
    aeval z (monomial (m + ∑ b, k b • Finsupp.single (o b) 1) c) =
      algebraMap R K c * (∏ i, z i ^ m i) * ∏ b, z (o b) ^ k b := by
  have h : monomial (m + ∑ b, k b • Finsupp.single (o b) 1) c =
      monomial m c * ∏ b, X (o b) ^ k b := by
    rw [← mul_one c, ← monomial_mul, monomial_sum_one, mul_one]
    simp only [Finsupp.smul_single_one, X_pow_eq_monomial]
  rw [h, map_mul, map_prod, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [map_pow, aeval_X]

theorem degree_complete_exponents (β : ι → B) (o : B → ι) (D : B → ℕ) (m : ι →₀ ℕ)
    (hD : ∀ b, fiber_exponent β b m ≤ D b) :
    (m + ∑ b, (D b - fiber_exponent β b m) • Finsupp.single (o b) 1).degree = ∑ b, D b := by
  rw [map_add, map_sum, Finsupp.degree_eq_sum m]
  simp only [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
  rw [← Finset.sum_fiberwise Finset.univ β (fun i => m i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Nat.add_sub_cancel' (hD b)

end is_polynomial_substitution

open is_polynomial_substitution in
public theorem polynomial_substitution_holds : is_polynomial_substitution := by
  intro ι B R K _ _ _ _ _ _ β o D P hβ hD
  refine ⟨fun y hy => ?_, fun κ y => ?_, ?_⟩
  · have hP := P.as_sum
    conv_rhs => rw [hP]
    rw [reindex_polynomial_by_degree, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [eval_monomial_add_single_sum, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have hQ : ∏ b, y (o b) ^ fiber_exponent β b m ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hy b)
    have hE : (∏ b, y (o b) ^ (D b - fiber_exponent β b m)) * ∏ b, y (o b) ^ fiber_exponent β b m =
        ∏ b, y (o b) ^ D b := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (hD m hm b)]
    have height_ratio_le : ∏ i, (y i / y (o (β i))) ^ m i =
        (∏ i, y i ^ m i) / ∏ b, y (o b) ^ fiber_exponent β b m := by
      simp only [div_pow, Finset.prod_div_distrib]
      rw [prod_pow_group_by_fibre β (fun b => y (o b)) m]
    rw [height_ratio_le, ← hE]
    field_simp
  · rw [reindex_polynomial_by_degree, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [eval_monomial_add_single_sum, eval_monomial_add_single_sum]
    simp only [hβ, mul_pow, Finset.prod_mul_distrib]
    rw [prod_pow_group_by_fibre β κ m]
    have hK : (∏ b, κ b ^ fiber_exponent β b m) * ∏ b, κ b ^ (D b - fiber_exponent β b m) = ∏ b, κ b ^ D b := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.add_sub_cancel' (hD m hm b)]
    rw [← hK]
    ring
  · rw [reindex_polynomial_by_degree]
    exact IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ (degree_complete_exponents β o D m (hD m hm))

end w_arith.AbelianHeights_1.Dual.DifferentialCoordinateSystem
