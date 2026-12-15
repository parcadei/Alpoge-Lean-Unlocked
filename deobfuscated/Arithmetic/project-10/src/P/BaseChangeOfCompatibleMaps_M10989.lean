import P.PolynomialBoundTransform_M43338
import P.FgAdjoinAndIsTranscendenceBasis_M11848

namespace w_arith.D
open NumberField Polynomial Ari_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def combined_degree_bound_3 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem homogeneous_of_map_homogeneous {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem WeightedMonicPolynomial.base_change_of_compatible_maps {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) (φ : R →+* K) : CommonFormallyEtaleHypersurfaceChart a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem witt_polynomial_map_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    witt_polynomial_map σ G = G.map (MvPolynomial.map (witt_constant_coeff_1.comp σ)) := by
  rw [witt_polynomial_map, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem combined_degree_bound_valid {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : generator_bound_condition cg) (hi : interpolation_bound_condition ci) :
    number_field_fiber_bound (combined_degree_bound_3 cg ci) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  obtain ⟨period_growth_condition_1, h_le_943, h_arg_869, h_arg_9016⟩ := hg a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  obtain ⟨Ei, h_loc_24041, h_arg_1640, h_arg_14104⟩ := hi a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases
  refine ⟨period_growth_condition_1 * Ei, mul_ne_zero h_le_943 h_loc_24041, ?_, fun p _ σ h_loc_19534 hkp => ?_⟩
  · calc derivation_finset_prod (period_growth_condition_1 * Ei) ≤ derivation_finset_prod period_growth_condition_1 + derivation_finset_prod Ei := translated_modular_norm.integer_height_mul_le _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add h_arg_869 h_arg_1640
      _ = (combined_degree_bound_3 cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [combined_degree_bound_3, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ period_growth_condition_1 := fun h => h_loc_19534 (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => h_loc_19534 (dvd_mul_of_dvd_right h period_growth_condition_1)
    have homogeneous_pred : h_arg_5326.IsHomogeneous (a - 1) :=
      homogeneous_of_map_homogeneous (IsFractionRing.injective (𝓞 F) F) h_mem_428.homogeneous_pred
    refine ⟨h_mem_428.a1, h_mem_428.N2, ?_, homogeneous_pred.map _, h_arg_14104 p σ hpi hkp, h_arg_9016 p σ hpg hkp⟩
    rw [witt_polynomial_map_eq_map]
    exact hne_107.base_change_of_compatible_maps _

end w_arith.D
