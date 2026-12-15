module
public import P.ExistsUniformTraceBound_M17694

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1
open MvPolynomial w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.LieSubalgebraReduction w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Field

variable {S : System} {lead : S.B → S.σ}

theorem minimal_prime_evaluation_of_det_not_mem (hl : S.valid_leading_assignment lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((combined_relation_ideal S) lead).minimalPrimes) (hΔ : (selected_jacobian_matrix S).det ∉ p) :
    (MinimalPrimeEvaluation S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  linear_condition_eq := hl
  minimal := hp
  delta_condition_eq := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exists_valuation_extension_adjoin y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def projective_image_of_jacobian (hl : S.valid_leading_assignment lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((combined_relation_ideal S) lead).minimalPrimes) (hΔ : (selected_jacobian_matrix S).det ∉ p) : S.ProjectiveImageCriterion lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (minimal_prime_evaluation_of_det_not_mem hl p hp hΔ).lifted_constraint_subspace

theorem jacobian_specialization_at_minimal_prime (hl : S.valid_leading_assignment lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((combined_relation_ideal S) lead).minimalPrimes) (hΔ : (selected_jacobian_matrix S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (projective_image_of_jacobian hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((projective_image_of_jacobian hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (minimal_prime_evaluation_of_det_not_mem hl p hp hΔ).exists_algebra_hom_on_generated_subalgebra x hx

end w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1

namespace w_arith.V.ValuationIntegralityCriterion
open MvPolynomial w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.LieSubalgebraReduction w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1 w_arith.V.ValuationIntegralityCriterion.polynomial_size_arithmetic_bound_1.Field

theorem exists_independent_linear_projections : polynomial_size_arithmetic_bound_1 := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((combined_relation_ideal S) lead).minimalPrimes ∧ (selected_jacobian_matrix S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => projective_image_of_jacobian hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (combined_relation_ideal S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [combined_relation_ideal, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (aeval_transformed_relation S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (selected_jacobian_matrix S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (aeval_matrix_det S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact jacobian_specialization_at_minimal_prime hl (e j).1 (e j).2.1 (e j).2.2 x hle

end w_arith.V.ValuationIntegralityCriterion
