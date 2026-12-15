import P.NatDegreePlanePolynomial_M26656

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

private theorem eventually_separable_of_irreducible {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun eva_108 => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ eva_108, C_1]

theorem eventually_separable_fiber (hk : 0 < k) (hφ : laurent_series_condition k φ.1) (hf : laurent_series_condition (k + 1) f.1) (hu : alg_hom_eq_of_separable_pow u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have exists_det_difference_representation : RingHom.ker (subst φ f) = Ideal.span {plane_polynomial_1 u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, subst_eq_zero_iff_dvd hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (plane_polynomial_1 u) :=
    (Ideal.span_singleton_prime (plane_polynomial_monic hk u).ne_zero).1 (exists_det_difference_representation ▸ RingHom.ker_isPrime _)
  simpa only [plane_polynomial_eval] using eventually_separable_of_irreducible (plane_polynomial_monic hk u)
    ((nat_degree_plane_polynomial hk u).trans_ne hk.ne') hp.irreducible

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
