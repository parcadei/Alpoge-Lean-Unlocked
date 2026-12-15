import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

namespace auxiliary_bound_condition_holds

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coeff_map_laurent_series (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem binary_polynomial_value_map (C : FixedPairDecomposition R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext k
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, map_sum]

theorem map_single_one_1 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [coeff_map_laurent_series, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem normalized_gap_basis_map (pl : ResidueMetricCompatibility) (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {M : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    (ρ : R →+* R') : (M.map ρ).theta_value_entry_nonvanishing :=
  ⟨((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toFixedPairDecomposition hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem pair_decomposition_compatible_map (pl : ResidueMetricCompatibility) (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {M D : CyclicInvariantDivisor R g n}
    (hM : M.theta_value_entry_nonvanishing) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.pair_decomposition_compatible_1 S b D) (ρ : R →+* R') :
    (M.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, blo_104⟩, hD, Φ, ⟨hI, wed_100⟩, hΦ⟩ := h
  obtain ⟨Φ', h_analytic_55, h_arg_10459⟩ := ((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have h_loc_16911 := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.toFixedPairDecomposition 1 Φ Φ' hD.1 hI h_analytic_55 h_arg_10459
  have h_loc_21879 := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at h_loc_16911
  have pairing_neg_left : Φ' ((M.map ρ).fif_100 (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.toFixedPairDecomposition.map ρ).fif_100 (ρ ∘ b)) = _
    rw [binary_polynomial_value_map, h_arg_10459, hΦ, map_single_one_1]
  refine ⟨⟨⟨fun h hh => ?_, h_loc_21879.1, hS, Φ', h_loc_16911, pairing_neg_left⟩, h_loc_21879.2.2.1 hN, ?_⟩,
    normalized_gap_basis_map pl cells hD ρ, Φ', ⟨h_loc_16911, fun i j => ?_⟩, pairing_neg_left⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.toFixedPairDecomposition.map ρ).exists_section_derivative_matrix
    rw [h_loc_21879.2.1]
    exact blo_104.map ρ
  · show ρ (M.val i j) = value_1 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [h_arg_10459, wed_100 i j]
    exact ((((pl R g D.toFixedPairDecomposition hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end auxiliary_bound_condition_holds

theorem auxiliary_bound_condition_holds : auxiliary_bound_condition_6 := by
  intro algebraic_coordinates_of_basis g n R R' ι _ _ ρ M _ _ hM
  refine ⟨auxiliary_bound_condition_holds.normalized_gap_basis_map algebraic_coordinates_of_basis.finite_valuation_data algebraic_coordinates_of_basis.cells hM ρ,
    fun S b D h => auxiliary_bound_condition_holds.pair_decomposition_compatible_map algebraic_coordinates_of_basis.finite_valuation_data algebraic_coordinates_of_basis.cells hM h ρ,
    fun M' exists_bounded_automorphy_factor_1 => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := exists_bounded_automorphy_factor_1.1 a
    exact ⟨ρ ∘ b, auxiliary_bound_condition_holds.pair_decomposition_compatible_map algebraic_coordinates_of_basis.finite_valuation_data algebraic_coordinates_of_basis.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := exists_bounded_automorphy_factor_1.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
