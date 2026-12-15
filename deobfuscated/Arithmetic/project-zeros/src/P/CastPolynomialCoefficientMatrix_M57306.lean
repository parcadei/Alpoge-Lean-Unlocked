module

public import P.IndexedAuxiliaryPolynomial_M67033
public import P.RelEqMapAddKernel_M41945
public import P.PolynomialCoefficientMatrixMulSameBoun_M02149
public import P.PeriodDiscriminantNeZero_M45787
public import P.RelAntitoneRight_M18295

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial
open scoped ENNReal

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem rel_100 {𝔟 : SaturatedSiegelFamilyData A.M} (h_loc_701 : 𝔟.polynomial_measure_principle) : 0 ≤ 𝔟.exi_111 := by
  have h := Fin_101.subspace_measure_nonneg_1 (𝔟.exists_glued_residue_data (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 (by simp) 1] at h
  simpa using h

theorem cast_polynomial_coefficient_matrix (r : ℤ[X]) (b : ℕ) :
    cast_int_matrix ℚ (rectangular_polynomial_matrix r b b) = rectangular_polynomial_matrix (r.map (Int.castRingHom ℚ)) b b :=
  map_polynomial_coefficient_matrix (Int.castRingHom ℚ) r b b

theorem polynomial_congruence_of_constant_ne_zero (ℓ : Nat.Primes) {𝔟 : SaturatedSiegelFamilyData A.M} (h_loc_701 : 𝔟.polynomial_measure_principle) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ local_polynomial_subspace F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (local_polynomial_subspace F ℓ 𝔟 b m)
        ((I ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix q b b)).map (rectangular_polynomial_matrix p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.exi_111)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.exi_111 - (A.pl ℓ).T.exi_111 I) := by
  have hg := PrimePolynomial_1.det_ne_zero_2 F m
  have h_prime_5 : (A.pl ℓ).T.PrincipalPartBasis (local_polynomial_subspace F ℓ 𝔟 b m) := (A.prime_congruence_1 ℓ _).1
  have hJC : local_polynomial_subspace F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := h_prime_5.1
  have hlg : Fin_101.eta_100 (𝔟.exists_glued_residue_data (F.E.g m) b) = b * 𝔟.exi_111 := SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 hg b
  have h_loc_3317 : (A.pl ℓ).T.exi_111 (local_polynomial_subspace F ℓ 𝔟 b m) = b * 𝔟.exi_111 := by
    rw [← hlg]
    exact (A.prime_congruence_1 ℓ _).2
  have hstab : ∀ r : ℤ[X], (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix r b b) ≤ local_polynomial_subspace F ℓ 𝔟 b m := fun r =>
    (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone (by
      rw [cast_polynomial_coefficient_matrix]
      exact SaturatedSiegelFamilyData.analytic_expansion_mul 𝔟 hg _ b))
  have h_loc_21243 : rectangular_polynomial_matrix q b b * rectangular_polynomial_matrix f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.PolynomialReduction.upper_half_plane_relation.polynomial_coefficient_matrix_mul_same_bound, ← Loc.PolynomialReduction.upper_half_plane_relation.coefficient_matrix_constant]
    exact Loc.PolynomialReduction.upper_half_plane_relation.coefficient_matrix_congr fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have hlo_148 : (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c : ℕ) (local_polynomial_subspace F ℓ 𝔟 b m) ≤
      (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix q b b) := by
    rw [← A.prime_condition_of_integral_family ℓ _ hJC c hc, ← h_loc_21243, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ (hstab f')
  have hX : ((𝔟.exists_glued_residue_data (F.E.g m) b).map (cast_int_matrix ℚ (rectangular_polynomial_matrix (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.exists_glued_residue_data (F.E.g m) b := by
    rw [PrimePolynomial_1.map_indeterminate_coefficient_matrix]
    exact SaturatedSiegelFamilyData.analytic_expansion_mul 𝔟 hg _ b
  have h1 := RelativeSubmoduleMeasure.rel_triangle_1 (A.pl ℓ).T.toRelativeSubmoduleMeasure (local_polynomial_subspace F ℓ 𝔟 b m)
    ((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix p b b))
    ((I ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix q b b)).map (rectangular_polynomial_matrix p b b))
  have h2 := RelativeSubmoduleMeasure.rel_map_le (A.pl ℓ).T.toRelativeSubmoduleMeasure (rectangular_polynomial_matrix p b b) (local_polynomial_subspace F ℓ 𝔟 b m)
    (I ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix q b b))
  have h3 : (A.pl ℓ).T.rel (local_polynomial_subspace F ℓ 𝔟 b m) ((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.exi_111)) := by
    rw [← hlg]
    exact ideal_average_estimate ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (local_polynomial_subspace F ℓ 𝔟 b m) (I ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.exi_111 - (A.pl ℓ).T.exi_111 I) := by
    refine (PrimeMatrixPolynomials.rel_antitone_right_1 _ (sup_le_sup_left hlo_148 I)).trans ?_
    refine (relative_power_bound_1 _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [interval_mass_eq_rank_sub _ hI h_prime_5 hIJ, h_loc_3317]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
