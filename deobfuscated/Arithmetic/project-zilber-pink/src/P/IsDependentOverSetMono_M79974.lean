import P.DerivationFinsetProd_M31363
import P.ExistsUniformValuationBoundOfIsAlgebra_M92289

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AckermannBounds_1
open MvPolynomial

theorem iterate_le_growth_bound_1 {k R : ℕ} (h : 4 * k ≤ R) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ A 1 R := (iterate_le_succ_level h).trans (ack_le_ack (by omega) le_rfl)
theorem special_linear_small_rank {k R : ℕ} (b : ContainsSpecialLinear_1 R) (h : k ≤ 16384 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ A 1 R := iterate_le_growth_bound_1 (by unfold ContainsSpecialLinear_1 at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem is_dependent_over_set_mono_1 (h : is_dependent_over_set R x) (l : R ≤ R') : is_dependent_over_set R' x := WeightedIrreducibilityBounds.mono h l
theorem projective_scaling_pos (h : is_dependent_over_set R x) : 1 ≤ R := WeightedIrreducibilityBounds.localized_indicator_weight_sub_eq h
theorem exists_int_eq_coordinate {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : is_dependent_over_set R (c : K) := weighted_bounds_int_cast h p
theorem zero_is_dependent (p : 1 ≤ R) : is_dependent_over_set R (0 : K) := jacobian_criterion_of_coordinate_powers_zero_left p
theorem dependent_add_1 (h : is_dependent_over_set R x) (h' : is_dependent_over_set R y) (l : 2 ≤ R) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (x + y) := WeightedIrreducibilityBounds.add h h' l
theorem dependent_mul (h : is_dependent_over_set R x) (h' : is_dependent_over_set R y) (l : 2 ≤ R) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (x * y) := WeightedIrreducibilityBounds.mul h h' l
theorem dependent_sum_of_card_le_1 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, is_dependent_over_set R (f a)) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (∑ a ∈ s, f a) := cont_diff_at_sum_smul c h
theorem dependent_finset_prod_1 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, is_dependent_over_set R (f a)) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (∏ a ∈ s, f a) := weighted_irreducibility_prod c h
theorem closed_projective_embedding_mono (h : ZeroFreePolydisc R P) (l : R ≤ R') : ZeroFreePolydisc R' P := GermExpressionBound.mono h l
theorem zero_free_polydisc_const (h : is_dependent_over_set R x) : ZeroFreePolydisc R (C x : MvPolynomial σ K) := germ_bound_const h
theorem zero_free_polydisc_variable (l : 1 ≤ R) (i : σ) : ZeroFreePolydisc R (X i : MvPolynomial σ K) := linearized_chart_variable_eq_coeff l i
theorem monomial_sum_bound {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, ZeroFreePolydisc R (f a)) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4] R) (∑ a ∈ s, f a) := coordinate_neighborhood_sum c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem polynomial_bounds_prod {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, ZeroFreePolydisc R (f a)) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (∏ a ∈ s, f a) :=
  germ_bound_finset_product n c h
theorem zero_free_polydisc_mul_1 (h : ZeroFreePolydisc R P) (h' : ZeroFreePolydisc R Q) (l : 2 ≤ R) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (P * Q) := GermExpressionBound.mul n h h' l
theorem zero_free_polydisc_bind_1 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, ZeroFreePolydisc R (f i)) (t : ZeroFreePolydisc R T) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[28] R) (bind₁ f T) := germ_bound_bind n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem dependent_inv (h : is_dependent_over_set R z) : is_dependent_over_set R z⁻¹ := WeightedIrreducibilityBounds.exi_104 h
theorem dependent_of_aeval_eq_zero {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, is_dependent_over_set R (p.coeff i)) (e : p.eval z = 0) :
    is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[8] R) z := weighted_bounds_of_root l p0 d h e

end PolynomialMethods.AckermannBounds_1
