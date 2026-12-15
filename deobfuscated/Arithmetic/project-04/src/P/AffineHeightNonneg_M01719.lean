import Mathlib
import P.WittCoordinateLift_M28223
import P.WeierstrassBoundOfCombinedConditions_M66642
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsMonicDivisionDegreeBound_M56924
import P.PeriodCurveEqMarkedCurve_M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3

noncomputable section

def cubic_splitting_with_bounded_finrank : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), weierstrass_point_condition_2 W l → curve_level_condition W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : PeriodPairCorrespondence (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (h_loc_21267 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), h_loc_21267 l1 = ι l ∧
          Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (h_loc_21267 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def weierstrass_arithmetic_condition_9 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    affineHeight_1 (φ x) = affineHeight_1 x

def weierstrass_arithmetic_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * affineHeight_1 l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def weierstrass_arithmetic_condition_37 : Prop := weierstrass_field_condition → analytic_zero_locus_closedness → U.has_weierstrass_expansion → cubic_splitting_with_bounded_finrank → weierstrass_arithmetic_condition_9 → weierstrass_arithmetic_condition → curve_level_le_weierstrass_height_bound_pow

def weierstrass_field_condition_2 : Prop := SiegelGeneratorStep → curve_level_le_weierstrass_height_bound_pow → uniform_complex_degree_bound → log_six_mul_le_rpow_bound → real_scale_for_approximation_and_curve_height

def weierstrass_number_field_condition_2 : Prop :=
  weierstrass_field_condition → analytic_zero_locus_closedness → U.has_weierstrass_expansion → cubic_splitting_with_bounded_finrank → weierstrass_arithmetic_condition_9 → weierstrass_arithmetic_condition → SiegelGeneratorStep → uniform_complex_degree_bound → log_six_mul_le_rpow_bound → real_scale_for_approximation_and_curve_height

open IntermediateField in
theorem affine_height_nonneg_3 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight_1 x := by
  unfold affineHeight_1 NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem one_lt_log_six : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem weierstrass_arithmetic_1 : weierstrass_arithmetic_condition_37 := by
  intro h_arg_4437 matrix_differential_condition_16 h_loc_13516 h_loc_12504 h_loc_23994 h_loc_19150 K _ _ W _ N l h_loc_1720 commute_adjoin_of_commute_pow hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_loc_13869, K1, _, _, h_loc_21267, l1, r, level_ne_one, hg, exists_normalized_moment_derivative⟩ := h_loc_12504 K W N l h_loc_1720 hst hN
  have h_loc_23988 : affineHeight_1 l1 = affineHeight_1 l := by
    rw [← h_loc_23994 K1 ℂ h_loc_21267 l1, level_ne_one, h_loc_23994 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight_1 l := affine_height_nonneg_3 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_loc_20091 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_19003 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_loc_19003
  have h_loc_18817 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have abv_100 := one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_loc_18817]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (ceil_scaled_log_height_bound (Module.finrank ℚ K) (affineHeight_1 l) N : ℝ) := Nat.le_ceil _
  have log_height_linear_family : lie_residual_commutes l1 Λ.N = 3 * affineHeight_1 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [lie_residual_commutes, h_loc_23988, h_loc_13869]
  generalize hℓ : ceil_scaled_log_height_bound (Module.finrank ℚ K) (affineHeight_1 l) N = ℓ at hceil ⊢
  have h_loc_9565 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have large_degree : 46000 ≤ ℓ := by exact_mod_cast h_loc_9565
  have h_loc_21473 : 1000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ ℓ := by
    rw [log_height_linear_family]; nlinarith
  have h_loc_19600 : Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N := by
    have := h_loc_19150 (ι l) Λ K1 h_loc_21267 l1 r level_ne_one hg
    rw [log_height_linear_family]; rw [h_loc_13869, h_loc_23988] at this
    rw [h_loc_18817]; linarith
  obtain ⟨F, hF0, h_le_5286, h_irred_35⟩ := h_arg_4437 (ι l) Λ ℓ K1 h_loc_21267 l1 r level_ne_one hg h_loc_19600 h_loc_21473 large_degree
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_ne_zero_224 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_lt_600 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < BoundedTranscendenceData ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_le_5286 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_loc_17868 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra eva_108
    exact commute_adjoin_of_commute_pow (h_loc_13516 K W l h_loc_1720 ι Λ.L1 Λ.weighted_density β hβ fun n hn => eva_108 ⟨n, hn⟩)
  have int_109 := matrix_differential_condition_16 (ι l) Λ (BoundedTranscendenceData ℓ) (LocalModelCompatibility ℓ) (quadratic_lt_local_model_bound ℓ (by omega)) _ h_ne_zero_224 h_lt_600 h_irred_35 h_loc_17868
  rw [h_loc_13869] at int_109
  exact int_109.trans (nonneg_of_filtration_level ℓ (by omega))

theorem weierstrass_field_property_1 : weierstrass_field_condition_2 := fun hS hI hL hB => hS hI hL hB

theorem weierstrass_number_field_property_2 : weierstrass_number_field_condition_2 := fun hA int_109 hU hL hH hR hS h_loc_12207 h_lt_646 =>
  weierstrass_field_property_1 hS (weierstrass_arithmetic_1 hA int_109 hU hL hH hR) h_loc_12207 h_lt_646

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3
