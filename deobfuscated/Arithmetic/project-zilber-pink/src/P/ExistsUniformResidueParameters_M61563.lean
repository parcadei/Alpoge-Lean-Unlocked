module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.WeightedMeasureComparison_M79285
public import P.UniformizationProjectiveTransform_M91296
public import P.PrimeWeightBoundOfUniformEstimate_M23749
public import P.RationalScaleSumEstimate_M43166
public import P.DetOneFamilyEstimate_M05526
public import P.IsRatSmul_M97998
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ReprLiftApply_M58307
public import P.UniformFamilyIntegralBound_M08896
public import P.PrimeCountingScaleBound_M91272
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

attribute [-instance] Ari_102.number_field_zeta_condition.instFactPrimeValNat_p

set_option maxHeartbeats 800000


private theorem separated_scale_estimate {S p a b q₁ specialize_first_variable d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_loc_15050 : 0 < specialize_first_variable)
    (ha : a ≤ p / q₁) (hb : b ≤ p / specialize_first_variable) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_le_6392 : 4 * p * S ^ 20 ≤ specialize_first_variable)
    (hlo_172 : specialize_first_variable * S ^ 40 ≤ q₁) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * specialize_first_variable / q₁ ≤ local_component_lifting S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have h_ne_zero_1000 : 0 < q₁ := lt_of_lt_of_le (by positivity) hlo_172
  have h_loc_6126 : local_component_lifting S = 1 / S ^ 20 := by unfold local_component_lifting; rw [inv_pow, one_div]
  have h_le_8137 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ h_ne_zero_1000 (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left h_le_8137 (by positivity)
    linarith
  have h2 : p / specialize_first_variable ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_loc_15050 (by positivity)]
    linarith
  have h_loc_4145 : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * specialize_first_variable / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_ne_zero_1000 (by positivity)]
    have h_loc_24931 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have shifted_commutator_sandwich_eq_zero : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have mul_106 : specialize_first_variable * (48 * d * S ^ 20) ≤ specialize_first_variable * S ^ 40 := by
      rw [h_loc_24931]; exact mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero h_loc_15050.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [h_loc_6126]
  linarith

private theorem normalized_constant_sum_bound {iterated_ratio_closure l R extension_set_of_finset : ℝ} {c₀ : ℕ} (hL : 2 ≤ iterated_ratio_closure) (hl : 2 ≤ l)
    (h_le_7037 : Real.log l ≤ iterated_ratio_closure) (hlo_118 : 0 ≤ R) (hR : R ≤ 41 * iterated_ratio_closure) (hc0 : 0 ≤ extension_set_of_finset) (hc : extension_set_of_finset ≤ iterated_ratio_closure) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * iterated_ratio_closure ^ c₀) +
      4 * extension_set_of_finset * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * iterated_ratio_closure ^ (c₀ + 41) := by
  have h := com_125.PrimePlaceMeasure.prime_counting_scale_bound (c₀ := c₀) hL hl h_le_7037 hlo_118 hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * iterated_ratio_closure ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have hlo_200 : 0 < l := by linarith
  have h_ne_zero_861 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have h_loc_24386 : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have coefficient_norm_4 : 1 ≤ iterated_ratio_closure := by linarith
  have e1 : 4 * extension_set_of_finset * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * extension_set_of_finset * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * extension_set_of_finset * X ≤ iterated_ratio_closure * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * extension_set_of_finset * X) ≤ (l⁻¹.toNNReal : ℝ) * (iterated_ratio_closure * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = iterated_ratio_closure * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ iterated_ratio_closure * (l * iterated_ratio_closure ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * iterated_ratio_closure ^ (c₀ + 41) := by ring

private theorem integer_matrix_map_cast (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨dif_105, hap, hH, -, hoff, -⟩ := com_125.PrimeDistribution_10.exists_separated_integer_matrices
  refine ⟨fun v => ?_, fun v v' h_loc_23247 => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)) from rfl, ← RingHom.map_det, dif_105 v, map_one]
  · have h := hap h_loc_23247
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v) i j : ℤ) : 𝓞 L) : L) = ((com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [com_125.PrimeDistribution_10.integer_matrix, polynomial_bound_by_sixth_power] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem FlatUltrafilterModel.exists_uniform_residue_parameters (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l η : ℝ) (q₁ specialize_first_variable : ℕ)
    [NeZero q₁] [NeZero specialize_first_variable] (U : ℝ → ℝ≥0) (X : characteristic_locus → mem_of_coordinate_extension w.D q₁) (Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    iterated_ratio_closure ^ c ≤ S → 100 * iterated_ratio_closure ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ specialize_first_variable) →
    (specialize_first_variable : ℝ) * S ^ 40 ≤ q₁ → siegel_uniformization_1 (exi_114 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U fun o => e₁ o + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) β (fun _ => q₁) (l * iterated_ratio_closure ^ c₀) (200 / S) →
    w.prime_weight_estimate_1 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o))
        (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => 2 * w.conjugate_integer_family β Y o)))
      (l * iterated_ratio_closure ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G iterated_ratio_closure l η q₁ specialize_first_variable _ _ U X Y f g hreg extension_size_le hL2 h_le_6265 h_le_110 hLc h_loc_3728 h_loc_7240 h_loc_18329 h_arg_12147 h_arg_11980 hlt_103 h_le_7212 exc_100 h_loc_14536
    hq₁ h_le_6392 h_arg_14765 hXY h_loc_6669 dedekind_valuation hfg h_mem_195
  obtain ⟨h_loc_2220, h_loc_22808, h_le_7296, h_le_4697⟩ := id hreg.1
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have h_mem_621 : w.extension_set_of_finset ≤ S := FlatUltrafilterModel.UltrafilterScale.extension_set_le w hreg
  have h_mem_842 : (Fintype.card w.D : ℝ) ≤ S := FlatUltrafilterModel.UltrafilterScale.elliptic_relation_descent w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hlo_200 : 0 < l := by linarith
  have coefficient_norm_4 : 1 ≤ iterated_ratio_closure := by linarith
  have h_le_8408 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_loc_17299 : iterated_ratio_closure ≤ S := by linarith
  have integral_polynomial_data_1 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have h_le_33 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_mem_1551 : S ≤ l := h_le_33.trans h_loc_7240
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_le_7037 : Real.log l ≤ iterated_ratio_closure := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_loc_14536 P₀ hP₀).2]
    exact (Real.log_le_log hlo_200 h1).trans (h_le_110 P₀ hP₀)
  have h_le_6960 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (h_le_110 P hP).trans h_loc_17299
  have hn3 : ∀ v : Fin 3, polynomial_bound_by_sixth_power v ≤ 6 := by
    intro v; fin_cases v <;> simp [polynomial_bound_by_sixth_power]
  have exists_residue_coordinates : ∀ P : Nat.Primes, ∃ E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → siegel_uniformization_1 (exi_114 E₆ E') ∧
      Indep E' (exi_114 (w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o)) E₆) ∧
      thi_100 (fun o => E₆ o ≠ w.pow_100 P 1 (w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) o)) +
        thi_100 (fun o => E' o ≠ w.pow_100 P 1 (w.conjugate_integer_family β Y o)) + 12 * Fintype.card w.D * (specialize_first_variable : ℝ) / q₁ ≤ local_component_lifting S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.GermExpressionBound := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_lt_117 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_le_2297 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_le_6587 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_loc_11138 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have h_loc_516 : (P : ℕ) ^ 1 ≤ specialize_first_variable := by
        have h1 := h_le_6392 P hP
        have h2 : (P : ℝ) ≤ specialize_first_variable := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.exists_unit_basis_image hSp β 1
      obtain ⟨h_loc_6843, A', hu, hi, abv_100, h'⟩ := com_125.Field.uniform_residue_of_unit_coordinate (w.is_transcendence_basis_sum_elim β) hXY (w.prime_power_reduction P hSp 1)
        ⟨j, by rw [← w.prime_power_sum_eq_sum_components hSp]; exact hj⟩ h_loc_11138 h_loc_516
      have h_loc_15050 : (0 : ℝ) < specialize_first_variable := by
        have : (0 : ℕ) < specialize_first_variable := Nat.pos_of_ne_zero (NeZero.ne specialize_first_variable)
        exact_mod_cast this
      refine ⟨h_loc_6843, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at abv_100 h'
      simp only [← w.prime_power_sum_eq_sum_components hSp] at abv_100 h'
      exact separated_scale_estimate h_loc_2220 h_lt_117 h_loc_15050 abv_100 h' (hq₁ P hP) (h_le_6392 P hP) h_arg_14765 (by positivity) h_mem_842
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using exists_residue_coordinates
  have h_loc_18310 : prime_family_estimate ω S 1 fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U :=
    com_125.PrimeDistribution_10.profile_bound_of_measurable_bounded (γ := fun _ => U) hS1 hS1 h_le_6960 fun _ _ => ⟨h_loc_6669, fun μ => by exact_mod_cast dedekind_valuation μ⟩
  have outside_exceptional_primes : ∀ v : Fin 3, ∃ (y : w.W.M.F) (subspace_discrepancy : Nat.Primes → ℝ),
      w.IsRat y (20 * √iterated_ratio_closure * √(1 + Real.log (√iterated_ratio_closure * S)) + 2) (l * iterated_ratio_closure ^ c₀) ∧ (∀ P, 0 ≤ subspace_discrepancy P) ∧
      ∑ P ∈ ω.S, ω.w P * subspace_discrepancy P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1),
        w.prime_power_residue_condition_1 P 1 (local_component_lifting S) E (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : 𝓞 L) * w.conjugate_integer_family β Y o)) →
        dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U) E) ≤ subspace_discrepancy P := by
    intro v
    have hV := h_mem_195 (fun _ => w.galois_translate β X fun o => (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : 𝓞 L) * w.conjugate_integer_family β Y o)
      (com_125.PrimeDistribution_10.uniform_single_coordinate (PrimeDistribution_10.uniformization_projective_transform hXY _))
    have ht : w.SublatticeShiftAndTailConditions ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U)
        (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : 𝓞 L) * w.conjugate_integer_family β Y o)) :=
      PrimeDistribution_10.local_prime_residue_estimate h_loc_18310 (fun _ => PrimeDistribution_10.galois_translate_compatibility hXY.1 _) fun P hP =>
        ⟨_, PrimeDistribution_10.uniformized_pair_estimate hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (polynomial_bound_by_sixth_power v) (hn3 v)⟩
    have h_loc_6445 : ∀ P ∈ ω.S, ∀ E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1), (siegel_uniformization_1 fun o α => E α o) →
        isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) P) E) ≤ √iterated_ratio_closure := by
      intro P hP E h_loc_22855
      have h := w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P (h_loc_14536 P hP).1 (fun _ => profile_sequence_bound h_loc_6669 ⟨1, dedekind_valuation⟩) (ϱ := 1)
        (fun _ μ _ => by simp [profile_sequence, dedekind_valuation μ]) h_loc_22855
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (h_le_110 P hP)
    have hν : 1 ≤ √iterated_ratio_closure := Real.one_le_sqrt.mpr coefficient_norm_4
    have h_loc_12526 : √iterated_ratio_closure ≤ S ^ 2 := by
      have h1 : √iterated_ratio_closure ≤ iterated_ratio_closure := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.prime_weight_bound_of_uniform_estimate hreg ht he hν h_loc_12526 h_loc_6445
  choose y subspace_discrepancy hyR eq_zero_of_rat_mul_integral hfe hfd using outside_exceptional_primes
  obtain ⟨h_ne_zero_650, hR'⟩ := com_125.PrimePlaceMeasure.log_scale_two_sided_bound (S := S) hL2 hS1 h_le_6265
  set R' : ℝ := 20 * √iterated_ratio_closure * √(1 + Real.log (√iterated_ratio_closure * S)) + 2 with h_arg_9986
  have uniform_points_of_field_descent : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * iterated_ratio_closure ^ c₀)) := by
    intro v
    have h := IsRat.is_rat_smul (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hlo_200.le] at h
  obtain ⟨dif_105, hap, hH, hoff⟩ := integer_matrix_map_cast L
  obtain ⟨-, -, -, hp, -, h_loc_19600⟩ := com_125.PrimeDistribution_10.exists_separated_integer_matrices
  have h_ne_zero_383 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_loc_22808
  have h_le_50 : 100 ≤ G := by linarith
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ G := h_mem_621.trans h_ne_zero_383
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_loc_22808)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_loc_3459 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have h_lt_43 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hlo_200.le
    push_cast
    nlinarith
  have h_le_5310 : iterated_ratio_closure ^ c₀ ≤ l := (pow_le_pow_right₀ coefficient_norm_4 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans h_mem_1551)
  have hB : ∑ _v : Fin 3, l * (l * iterated_ratio_closure ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * iterated_ratio_closure ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_5310 hlo_200.le) hlo_200.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans h_le_4697
  obtain ⟨w₀, hw₀, hM⟩ := det_one_family_estimate w ω h_le_50 hω combine_polynomial_atlases hδ hδ1
    (fun v => (com_125.PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L)) dif_105 hap hH hp hoff (by norm_num) h_loc_3459 h_loc_19600
    uniform_points_of_field_descent hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * iterated_ratio_closure ^ (c₀ + 41)) := by
    have h := IsRat.is_rat_smul hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (normalized_constant_sum_bound hL2 exc_100 h_le_7037 h_ne_zero_650 hR'
      (by linarith [w.basis_card_pos, w.card_domain_le_bound]) extension_size_le)⟩
  have h_loc_20930 := com_125.PrimePlaceMeasure.scaled_length_le_pow (l := l) h_loc_2220 h_loc_17299 (by linarith) hR'
  have h_mem_1671 : ∀ τ, local_component_lifting S ≤ τ → ∀ P ∈ ω.S,
      w.prime_power_residue_condition_1 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o))
          (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 2 * w.conjugate_integer_family β Y o))) := by
    intro τ hτ P hP
    have h := (PrimeDistribution_10.uniform_residue_pair_of_large_prime hXY (h_loc_14536 P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : prime_family_estimate ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using h_le_6960 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact profile_sequence_bound (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact profile_sequence_bound (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, profile_sequence] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.SublatticeShiftAndTailConditions ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o))
        (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 2 * w.conjugate_integer_family β Y o))) :=
    PrimeDistribution_10.local_prime_residue_estimate hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using PrimeDistribution_10.galois_translate_compatibility (β := β) hXY.1 6
      · simpa using PrimeDistribution_10.galois_translate_compatibility (β := β) hXY.1 2) fun P hP => ⟨_, h_mem_1671 _ le_rfl P hP⟩
  have h_loc_17262 : local_component_lifting S ≤ 4 * local_component_lifting S := by
    have : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
    linarith
  have has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * ∑ v, subspace_discrepancy v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * subspace_discrepancy v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_loc_18716 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_loc_7240
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hlo_200]
    have h_loc_9582 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_loc_102 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.dist_le_of_rare_residue_error P (l⁻¹.toNNReal • w₀))
      (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, subspace_discrepancy v P + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl fun P hP hQ => ?_
    have h := PrimePlaceMeasure.weighted_measure_comparison w (hω hP) (h_loc_14536 P hP).1 exc_100 h_loc_6669 dedekind_valuation (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => subspace_discrepancy v P)
      (fun v => hfd v P hP _ (PrimeDistribution_10.uniformized_pair_estimate hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (polynomial_bound_by_sixth_power v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.rational_scale_sum_estimate hreg ht hyw h_loc_20930
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => h_mem_1671 _ h_loc_17262 P hP) (g := fun P => ∑ v, subspace_discrepancy v P)
    (fun P => Finset.sum_nonneg fun v _ => eq_zero_of_rat_mul_integral v P) he has_independent_restrictions h_loc_8553
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end com_125.Field.Quantitative_1
