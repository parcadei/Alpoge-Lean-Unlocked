import Mathlib
import P.BoundedCoefficientFamily_M44476
import P.EqZeroOfInverseEval_M13901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.PolynomialCoordinates_5

open Polynomial IntermediateField residue_matrix_condition_6.M.PolynomialValuation_7

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem uniformizer_condition_for_add_valuation {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]
    {s : K} (hK : FiniteDimensional exists_integral_lift_of_integer⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin exists_integral_lift_of_integer {s}) y := by
  classical
  let A := Algebra.adjoin exists_integral_lift_of_integer {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton exists_integral_lift_of_integer s⟩ : A) : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin exists_integral_lift_of_integer {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap exists_integral_lift_of_integer K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A exists_integral_lift_of_integer⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension exists_integral_lift_of_integer⟮s⟯ K
  have h_loc_241 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← to_add_valuation_nonneg_iff]
    refine hy (to_add_valuation (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_loc_241 P (algebraMap exists_integral_lift_of_integer A c)
      have h2 := h_loc_241 P (algebraMap exists_integral_lift_of_integer A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap exists_integral_lift_of_integer K c) * P.valuation K (algebraMap exists_integral_lift_of_integer K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap exists_integral_lift_of_integer K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [valuation_eq_standard, additive_valuation, this]; simp
    · rw [to_add_valuation_nonneg_iff]
      exact h_loc_241 P ⟨s, Algebra.self_mem_adjoin_singleton exists_integral_lift_of_integer s⟩
    · rw [valuation_eq_standard, additive_valuation, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end residue_matrix_condition_6.X.PolynomialCoordinates_5
