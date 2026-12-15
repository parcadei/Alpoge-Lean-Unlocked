module
public import P.UniformTestBounds_M41613
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open Polynomial IntermediateField.algebraAdjoinAdjoin w_arith.V.EffectiveForm_1

namespace SzpiroConjectureSharp_1

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem adjoin_is_integrally_closed_of_independent {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def specialization_hom (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem algebra_map_comp_eq_aeval (z : Fin n → K) :
    (algebraMap (ring z) K).comp (specialization_hom z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [specialization_hom]) fun i => by simp [specialization_hom]

theorem aeval_map_eq_section_eval (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (specialization_hom z)) = eval_section_at_point z y P := by
  rw [aeval_def, eval₂_map, algebra_map_comp_eq_aeval]
  rfl

theorem mem_adjoin_insert_of_mem_adjoin {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end SzpiroConjectureSharp_1

open SzpiroConjectureSharp_1 in
public theorem sharp_szpiro_of_transfer : SzpiroConjectureSharp_1 := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨h_monic_17, scaled_root_bound, -, hgen⟩ := hW
  haveI := adjoin_is_integrally_closed_of_independent hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (specialization_hom z), h_monic_17.map _, by rw [← aeval_def, aeval_map_eq_section_eval, scaled_root_bound]⟩
  have definable_irreducible_chart_criterion : IsIntegral (gen z) y := hyA.tower_top
  have h_loc_4613 : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← h_loc_4613]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic definable_irreducible_chart_criterion.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact definable_irreducible_chart_criterion.fg_adjoin_singleton⟩
  have h_loc_16134 := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [h_loc_16134, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (specialization_hom z)) (by rw [aeval_map_eq_section_eval]; exact scaled_root_bound)
  have has_deriv_at_radial_eval : eval_section_at_point z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← aeval_map_eq_section_eval, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [has_deriv_at_radial_eval, mul_comm c, mul_assoc]
  exact mem_adjoin_insert_of_mem_adjoin (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end w_arith.polynomial_submodule_integrality_condition
