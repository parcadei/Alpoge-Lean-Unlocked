import P.ValuationBoundOfFourTermRelation_M65069
import P.ExistsCoeffsMulCoordinate_M13648

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3 disjoint_coordinate_field_criterion

theorem disjoint_coordinate_field_criterion : root_translation_condition := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.minimal_relation_of_independent_eval
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let extend_rational_matrix_algebra := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis extend_rational_matrix_algebra
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis extend_rational_matrix_algebra
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with h_arg_1444
  set y : AdjoinRoot G := AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p) with h_arg_2900
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * det_eq_vandermonde_sum G) ^ p) with h_arg_5646
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * det_eq_vandermonde_sum G)) with h_arg_2180
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [h_arg_5646, h_arg_1444, h_arg_2900, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have h_ne_zero_829 : Δ ≠ 0 := by
    intro h
    have := hA.degree_lt_discriminant_degree
    rw [h, natDegree_zero] at this
    omega
  have h_loc_3015 : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [h_arg_1444, map_pow, map_pow, ← hA.norm]
  have h_loc_16518 : Algebra.norm K[X] w = Φ ^ p := by rw [h_arg_5646, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ h_ne_zero_829 hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at h_loc_16518
    exact pow_ne_zero _ h_loc_3015 h_loc_16518.symm
  obtain ⟨hfx, h_loc_24488⟩ := exists_finite_quotient_associated (K := K) extend_rational_matrix_algebra hx0
  obtain ⟨hfw, h_mem_2021⟩ := exists_finite_quotient_associated (K := K) extend_rational_matrix_algebra hw0
  set J := Ideal.span {x, w} with h_loc_2352
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_le_8654 : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := finite_quotient_of_ideal_le hxJ
  have h_loc_1975 : (exists_coeffs_mul_coordinate K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (quotient_charpoly_dvd hxJ).trans (hnx ▸ h_loc_24488.dvd)
  have h_loc_18626 : (exists_coeffs_mul_coordinate K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (quotient_charpoly_dvd h_le_8654).trans (h_loc_16518 ▸ h_mem_2021.dvd)
  set γ := gcd Δ Φ with h_arg_3359
  have h_ne_zero_669 : γ ≠ 0 := fun h => h_ne_zero_829 ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd h_loc_3015
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have h_loc_2170 : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' h_ne_zero_669 (gcd_dvd_left Δ Φ)).symm
  have h_loc_7179 : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' h_ne_zero_669 (gcd_dvd_right Δ Φ)).symm
  have hlo_102 : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [h_loc_2170, h_loc_7179]
    linear_combination (-(γ ^ p)) * hαβ
  have h_loc_5803 : (exists_coeffs_mul_coordinate K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    hlo_102 ▸ dvd_add (dvd_mul_of_dvd_right h_loc_1975 α) (dvd_mul_of_dvd_right h_loc_18626 β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (exists_coeffs_mul_coordinate K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_loc_5803 (pow_ne_zero _ h_ne_zero_669)
  have h_lt_562 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (exists_coeffs_mul_coordinate K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h_loc_24488)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with h_loc_21268
  let base_change_morphism : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have exists_det_difference_representation : J.restrictScalars K ≤ LinearMap.ker base_change_morphism := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ base_change_morphism exists_det_difference_representation ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have h_loc_8363 := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end w_arith.IntegralPoints_1
