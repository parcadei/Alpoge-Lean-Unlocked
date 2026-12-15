import P.OneLeValuationCover_M96812
import P.ExistsUniformTraceBound_M72284
import P.PolynomialConditionOfIntegralCorrectio_M05004
import P.ExistsPermIffConstantOnClasses_M39343
import P.MvPolynomialOfUnivariate_M91406
import P.PolynomialAbsValueProperty_M57699
import P.ExistsRescaledParameterBounds_M23900
import P.NumberFieldPolynomialAbsoluteValueBoun_M38194
import P.CompareLocalMeasureProfiles_M62615
import P.ExistsSplittingGenerator_M72437
import P.DedekindCoefficientBound_M24831
import P.AbsoluteValueNormalizationHolds_M63822
import P.NumberFieldAbsBound_M95483
import P.FinitePolynomialStatement_M53667
import P.AbsoluteValueCondition_M11845
import P.AbsoluteValueBoundHolds_M60484
import P.GaloisPrimeSetEstimate_M05000
import P.NumberFieldAbsoluteEstimate_M93785
import P.ValuationMonicRootLeOne_M81782
import P.HeightParameterEstimate_M46211
import P.AbsEvalLeOfCoeffBound_M95111
import P.GaloisExtensionProperty_M79074
import P.MemOfCoordinateExtension_M91594

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module Polynomial w_arith.V.EffectiveForm_1
open DenseRationalPlaceSystem

namespace polynomial_bound_of_lift_2

theorem lt_prime_power_window_2 {G : ℕ → ℕ} (hG : V.EffectiveForm_1.Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : V.EffectiveForm_1.Num_100 G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (lt_prime_power_window_2 hG _).le

theorem scaled_error_le_of_pow_le {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem pol_103 {G G' : ℕ → ℕ} (hL : V.EffectiveForm_1.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (congruent_one_pow : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have exh_100 : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (scaled_error_le_of_pow_le hd) (le_trans (hG.2 g) (lt_prime_power_window_2 hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_loc_21002 : G^[3] g ≤ G^[99] g := iterate_mono_of_prime_power_window hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans h_loc_21002 (hL.2 g)
  have h_loc_2751 : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at h_loc_2751
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have hlo_200 : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | has_matrix_derivative_at_ratio
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast has_matrix_derivative_at_ratio))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ hlo_200
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left exh_100 (by positivity)
  linarith

theorem weight_add_log_discr_nonneg {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ finite_place_set_weight S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ finite_place_set_weight S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end polynomial_bound_of_lift_2

theorem polynomial_bound_of_lift_2 : number_field_polynomial_bound_33 := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have h_loc_8650 := absolute_value_condition_6
  have h_loc_19495 := absolute_value_of_dedekind (AbelianHeights_1.dedekind_galois_estimate AbelianHeights_1.integer_ring_galois_estimate
    AbelianHeights_1.number_field_galois_condition_holds AbelianHeights_1.galois_descent_condition_holds AbelianHeights_1.galois_extension_condition_holds) h_loc_8650
  have hlo_168 := number_field_absolute_estimate finite_polynomial_statement h_loc_8650
  have h_loc_11276 := intermediate_field_of_dedekind
  have ring_hom_ext_of_surjective_mod := absolute_value_bound_holds_3
  have hgg : g ≤ G g := (polynomial_bound_of_lift_2.lt_prime_power_window_2 hG g).le
  have exists_weighted_homogeneous_monic_relation : g * d ^ d ≤ G g := by
    have := polynomial_bound_of_lift_2.scaled_error_le_of_pow_le hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have h_loc_3309 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have h_loc_6186 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        vector_height y ≤ (1 + ε') * (finite_place_set_weight (exceptional_places y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL exists_weighted_homogeneous_monic_relation) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have height_bound_prod : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact height_bound_prod.ne_zero hf.symm
  have scaled_root_bound : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (scaled_root_bound ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_inj_141 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_loc_13819 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_loc_13819]; exact separable_prod_X_sub_C_iff.2 h_inj_141))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← scaled_root_bound]
  have h_loc_3471 := DenseRationalPlaceSystem.abs_value_of_extension.uniform_bound_of_degree_control h_loc_8650 h_loc_19495 hlo_168 h_loc_11276 hε'0 hB' hF f β h_inj_141
    h_loc_13819 htop
  have hh : vector_height α = finrank K E * vector_height β := by
    unfold vector_height
    rw [← ring_hom_ext_of_surjective_mod K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := polynomial_bound_of_lift_2.pol_103 hL hd h_loc_3309
  have hs := polynomial_bound_of_lift_2.weight_add_log_discr_nonneg (F := F) {w : FinitePlace F | ¬ iterated_derivative_bound f w}
  have hx := mul_le_mul_of_nonneg_right h_loc_6186 hs
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
