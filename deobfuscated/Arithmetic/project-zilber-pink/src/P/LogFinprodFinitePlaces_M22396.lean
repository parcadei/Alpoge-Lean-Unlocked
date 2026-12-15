module
public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open NumberField

namespace ideal_norm_factorization_bound_condition

theorem finite_place_ne_zero {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx

theorem infinite_place_ne_zero {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx

theorem log_finprod_finite_places {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact finite_place_ne_zero hx w

theorem log_product_infinite_places {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (infinite_place_ne_zero hx v)

end ideal_norm_factorization_bound_condition

open ideal_norm_factorization_bound_condition in
theorem ideal_norm_condition_holds : ideal_norm_factorization_bound_condition := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, log_product_infinite_places hx, log_finprod_finite_places hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (infinite_place_ne_zero hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
