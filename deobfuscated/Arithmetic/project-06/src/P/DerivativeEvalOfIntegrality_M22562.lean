module
public import P.ValuationLeOneOfIsIntegral_M71587

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable {x : F} (hx : valuation_tuple_condition k x)
include hx

theorem derivative_eval_of_integrality {y : F} (hy : ∀ P : PadicComplexValuation k F, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : PadicComplexValuation k F, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_adjoin_transcendental hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have h_loc_19519 : IsIntegral (Algebra.adjoin k {x}) y := (is_integral_iff_mem_add_closure hx y).mpr hy
  have h_finite_2 : IsIntegral (Algebra.adjoin k {x}) f := (is_integral_iff_mem_add_closure hx f).mpr hf
  have h_loc_4297 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have h_loc_7392 : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_4297.isAlgebraic, h_loc_7392]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop h_loc_19519
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure h_loc_19519 ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (h_finite_2.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have eva_108 : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ eva_108, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end IntermediateFieldArithmetic
