module
public import P.ExistsValuationAdaptedCoordinates_M06728
public import P.DerivationMvPolynomialAeval_M76905

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.LocalReductionData
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] (M : LocalReductionData p k K A) (d : Derivation k K K)

theorem frobenius_lift_differential (φ : M.Lift) :
    ResidueDerivation p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.compare_local_measure_profiles u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have factorial_smul_divided_power : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have ten_101 : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.local_profile_comparison, map_add, derivation_witt_addition_correction]
    ring
  · rw [φ.triangular_witt_pullback, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      factorial_smul_divided_power, factorial_smul_divided_power, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← ten_101 (M.red u), ← ten_101 (M.red v)]
    ring
  · rw [φ.residue_polynomial_map_1, M.residue_expansion_of_constant, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem derivation_lift_identity (hd : d M.exists_valuation_adapted_coordinates = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.compare_local_measure_profiles u) =
      d (M.red u) ^ p * (M.exists_valuation_adapted_coordinates ^ (p - 1) + d (φ.compare_local_measure_profiles M.coord)) := by
  have h := M.residue_derivation_eq_coord_mul hd (M.frobenius_lift_differential d φ) u
  simp only [LocalReductionData.exists_valuation_adapted_coordinates] at hd ⊢
  rw [h, hd, mul_one]

end w_arith.scalar_extension_condition_1.LocalReductionData
