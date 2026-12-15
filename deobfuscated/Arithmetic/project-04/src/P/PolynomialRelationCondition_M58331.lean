import P.NumberFieldHeightBoundCondition_M45419
import P.AlgebraicOverPolynomialRing_M54593
import P.TraceSmulEqAevalSmul_M96710

open w_arith.V.SchemeSetting_1 MvPolynomial w_arith.Hyperbolic_1.AlgebraicCoordinateIndependence

namespace w_arith.Hyperbolic_1

theorem polynomial_relation_condition_103 : reduction_condition := by
  intro h_le_1179 k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := algebra_map_injective_of_independent hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    finite_dimensional_of_projective_image hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, log_height_linear_family, hhx⟩ := exists_denominator_for_integrality hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have blo_104 : ∀ b, ∃ J, AlgebraicCoordinateIndependence.valuation_compatible_subalgebra k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      exists_compatible_of_integral h_le_1179 hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J blo_104 using blo_104
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 log_height_linear_family),
      fun b => (blo_104 b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, h_loc_18740, h_loc_16134⟩ := exists_integral_trace_denominator (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, AlgebraicCoordinateIndependence.valuation_compatible_subalgebra k ξ J (bv a) := fun a =>
      exists_compatible_of_integral h_le_1179 hξ.1 hφ (h_loc_18740 a)
    choose C0 analytic_geometry using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 coefficient_linear_map_3 hs => ?_⟩
    have key := polynomial_localization_of_nonzero_discriminant (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) h_le_1179 hξ.1 hφ
      bv Δ hΔ h_loc_16134 (C0 := Finset.univ.sup C0)
      (fun a => (analytic_geometry a).mono (Finset.le_sup (Finset.mem_univ a))) Y h log_height_linear_family hhx s h0 coefficient_linear_map_3 hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end w_arith.Hyperbolic_1
