import Mathlib
import P.ExistsMonicDivisionDegreeBound_M56924
import P.WeierstrassMultivariateIdentity_M36469
import P.WeierstrassDifferentialIdentity_M47005

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

noncomputable section

def number_field_polynomial_hypothesis_3 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * BoundedTranscendenceData ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def number_field_coefficient_hypothesis : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N →
    46000 ≤ ceil_scaled_log_height_bound (Module.finrank ℚ K1) (affineHeight_1 l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * BoundedTranscendenceData (ceil_scaled_log_height_bound (Module.finrank ℚ K1) (affineHeight_1 l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ ceil_scaled_log_height_bound (Module.finrank ℚ K1) (affineHeight_1 l1) Λ.N ^ 90

namespace NumberFieldPolynomial_2

theorem exists_nonzero_integer_polynomial (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro h_loc_23187
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [h_loc_23187, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end NumberFieldPolynomial_2

theorem number_field_polynomial_principle_1 : number_field_polynomial_hypothesis_3 := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh h_le_7570 h_le_7047 hβ
  obtain ⟨F, hF0, h_diff_80, h_irred_35⟩ := weierstrass_multivariate_identity l Λ ℓ K1 ι l1 r hι hg hh h_le_7570 h_le_7047
  obtain ⟨hne_106, h_loc_19712⟩ := NumberFieldPolynomial_2.exists_nonzero_integer_polynomial F (BoundedTranscendenceData ℓ) hF0 h_diff_80
  have h1 : Λ.N ≤ (144 * BoundedTranscendenceData ℓ) ^ 6 :=
    weierstrass_differential_identity l Λ (BoundedTranscendenceData ℓ) (LocalModelCompatibility ℓ) (quadratic_lt_local_model_bound ℓ (by omega)) _ hne_106 h_loc_19712 h_irred_35 hβ
  exact ⟨h1, h1.trans (nonneg_of_filtration_level ℓ (by omega))⟩

theorem number_field_univariate_property : number_field_coefficient_hypothesis := by
  intro l Λ K1 _ _ ι l1 r hι hg hh h_le_7047 hβ
  refine number_field_polynomial_principle_1 l Λ _ K1 ι l1 r hι hg hh ?_ h_le_7047 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤
      (ceil_scaled_log_height_bound (Module.finrank ℚ K1) (affineHeight_1 l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (lie_residual_commutes l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (ceil_scaled_log_height_bound (Module.finrank ℚ K1) (affineHeight_1 l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end residue_matrix_condition_6.WeierstrassPolynomials_1
