module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.BaseChangeCompatibilityCongr_M14479
public import P.LocalIntegerObservableEstimate_M92997
public import P.ExistsUniformResidueParameters_M61563
public import P.ReprLiftApply_M58307
public import P.ScaleProfileNonneg_M29798
public import P.PrimeIntervalDifferenceBound_M36015
public import P.PrimeIntervalScaleBound_M99365
public import P.PrimeLocalMeanSquareBound_M36564
public import P.ExistsSeparatedIntegerMatrices_M50435

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125.Field

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.ultrafilter_extension_scale_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    iterated_ratio_closure ^ c ≤ S → 100 * iterated_ratio_closure ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ iterated_ratio_closure → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) β (fun _ => q₁) (l * iterated_ratio_closure ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * scale_profile_1 η (μ / l)).toNNReal) ∧
      w.BaseChangeCompatibility ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) β (fun _ => q₁) (l * iterated_ratio_closure ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := FlatUltrafilterModel.exists_uniform_residue_parameters L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G iterated_ratio_closure l η q₁ _ U hreg extension_size_le hL special_linear hPL hLc h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212 h_le_7100 hl hP h_mem_1198 h_loc_6669 dedekind_valuation h_loc_20672 h
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hlo_200 : (0 : ℝ) < l := by linarith
  have eva_108 : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.sum_fiber_eq_sum_sigma
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, h_arg_2985⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) eva_108
  set specialize_first_variable : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with h_le_6392
  have h_mem_1934 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ specialize_first_variable := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h_arg_2985 P hP'
    have h_le_6587 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ h_le_6587
      linarith
    exact h2.trans (Nat.le_ceil _)
  have h_lt_578 : 0 < specialize_first_variable := by
    have := h_mem_1934 P₀ hP₀
    have h_le_1176 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < specialize_first_variable := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero specialize_first_variable := ⟨h_lt_578.ne'⟩
  have h_loc_12102 : (specialize_first_variable : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (specialize_first_variable : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := h_mem_1198 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have hlo_139 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (specialize_first_variable : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have h_le_2297 : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have abv_100 : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, h_arg_11680⟩ := exists_local_uniform_joint_extension (D := w.D) q₁ specialize_first_variable
  have h_mem_1883 : ∀ P ∈ ω.S, ∃ h_arg_3832 γ₂ : ℝ → ℝ≥0, Measurable h_arg_3832 ∧ Measurable γ₂ ∧ (∀ μ, (h_arg_3832 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_arg_3832 μ - PrimeLocalAnalysis.exists_aeval_compatible_specialization η l = PrimeLocalAnalysis.exists_bounded_degree_map η l μ) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.exists_derivation_over_algebraic_extension.weighted_residue_function P h_arg_3832 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.weighted_residue_function P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.exists_derivation_over_algebraic_extension.prime_interval_scale_bound (hP P hP').1 (w.exists_derivation_over_algebraic_extension.exists_int_of_linear_tests.1 P) hη h_le_7212 hl (hP P hP').2 h_loc_6669 dedekind_valuation h_loc_20672
  choose! h_arg_3832 γ₂ hγ using h_mem_1883
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => mat_100 (P : ℕ) (h_arg_3832 P) μ / l.toNNReal) else 0
    with h_arg_5757
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => mat_100 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with h_arg_11927
  have h_loc_24901 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (mat_100 (P : ℕ) γ) := by
    intro P γ h_le_3720
    unfold mat_100
    rw [w.exists_derivation_over_algebraic_extension.exists_int_of_linear_tests.1 P]
    exact h_le_3720.indicator measurableSet_Ioo
  have h_loc_19270 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((mat_100 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ h_le_3021 μ
    have hc : (mat_100 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold mat_100
      by_cases h : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact h_le_3021 μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ hlo_200.le, div_le_iff₀ hlo_200]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_arg_5757, hP', if_true]
      exact ((h_loc_24901 P _ (hγ P hP').1).div_const _)
    · simp only [h_arg_5757, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_arg_11927, hP', if_true]
      exact ((h_loc_24901 P _ (hγ P hP').2.1).div_const _)
    · simp only [h_arg_11927, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_arg_5757, hP', if_true]
      exact h_loc_19270 P _ (hγ P hP').2.2.1 μ
    · simp only [h_arg_5757, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_arg_11927, hP', if_true]
      exact h_loc_19270 P _ (hγ P hP').2.2.2.1 μ
    · simp only [h_arg_11927, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * scale_profile_1 η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [h_arg_5757, hP', if_true]
    exact prime_interval_difference_bound (w.exists_derivation_over_algebraic_extension.exists_int_of_linear_tests.1 P) hη h_le_7212 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have h_loc_1352 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      measurable_bounded_on_fundamental_interval (P : ℕ) γ ∧ measurable_bounded_on_fundamental_interval (P : ℕ) (mat_100 (P : ℕ) γ) := by
    intro P γ h_le_3720 h_le_3021
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (h_le_3021 μ)
    have hcb : ∀ μ, mat_100 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold mat_100
      by_cases h : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨h_le_3720, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨h_loc_24901 P γ h_le_3720, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : characteristic_locus → ZMod (P : ℕ)) (c : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
      siegel_uniformization_1 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = Ari_102.PrimeLocalAnalysis.homogeneous_gluing_base_change e₁ e₂ (c : ℤ) := by
      funext ω
      simp [Ari_102.PrimeLocalAnalysis.homogeneous_gluing_base_change]
    rw [h2]
    exact polynomial_point_condition.uniformization_shear_3 he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨h_loc_529, h_loc_6888, h_le_5256, h2b, -, h_loc_11649⟩ := hγ P hP'
    obtain ⟨mul_vec_mem, h_arg_5034⟩ := h_loc_1352 P _ h_loc_529 h_le_5256
    obtain ⟨p2, h_arg_14811⟩ := h_loc_1352 P _ h_loc_6888 h2b
    have h_loc_7277 : siegel_uniformization_1 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [h_arg_5757, h_arg_11927, hP', if_true]
    rw [smul_metric_cone_box, w.exists_derivation_over_algebraic_extension.prime_local_mean_square_bound (hP P hP').1 (w.exists_derivation_over_algebraic_extension.exists_int_of_linear_tests.1 P) hlo_200 mul_vec_mem h_arg_5034 h_loc_7277,
      w.exists_derivation_over_algebraic_extension.prime_local_mean_square_bound (hP P hP').1 (w.exists_derivation_over_algebraic_extension.exists_int_of_linear_tests.1 P) hlo_200 p2 h_arg_14811 mem_subfield_of_algebraic_sequence]
    exact h_loc_11649 e₁ e₂ he
  have h_le_8712 : iterated_ratio_closure ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_loc_7251 := hc₂ w ω β S G iterated_ratio_closure l η q₁ specialize_first_variable U X Y f g hreg extension_size_le hL special_linear hPL h_le_8712 h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212 hl hP
    h_mem_1198 h_mem_1934 h_loc_12102 hXY h_loc_6669 dedekind_valuation hfg h
  have h_loc_17299 : iterated_ratio_closure ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_loc_17299
  have h_loc_18101 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_arg_11980, fun P hP' => ?_⟩
    have := h_mem_1198 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_6587 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have int_109 : siegel_uniformization_1 (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) := uniform_translate_coordinates_mul (w.is_transcendence_basis_sum_elim β) hXY 6
  have hV₂ : Loc (w.conjugate_integer_family β (w.galois_translate β X fun o => 2 * w.conjugate_integer_family β Y o)) := translated_coordinates_residue_bound (w.is_transcendence_basis_sum_elim β) h_arg_11680 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have bounded_field_representation_one : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => profile_sequence_bound (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using exh_100 P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((profile_sequence (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [profile_sequence, hm0, if_true]
        linarith [hb P μ]
      · simp only [profile_sequence, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have h_loc_10566 : prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) := bounded_field_representation_one f hfm hfb
  have h_loc_24504 : prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (g P)) := bounded_field_representation_one g hgm hgb
  have hst : prime_family_estimate ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using exh_100 P hP'⟩
    · cases α with
      | inl a => exact (h_loc_10566.1 P hP').1 a
      | inr a => exact (h_loc_24504.1 P hP').1 a
    · cases α with
      | inl a => exact (h_loc_10566.1 P hP').2 a m μ
      | inr a => exact (h_loc_24504.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1)),
      w.prime_power_residue_condition_1 P 1 (local_component_lifting S) (Sum.elim E E')
        (Sum.elim (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o))
          (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => 2 * w.conjugate_integer_family β Y o))) ∧
        Indep (fun o α => E' α o)
          (exi_114 (fun o (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.GermExpressionBound := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := h_mem_1198 P hP'
      have h_le_2297 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have h_loc_22842 : (P : ℕ) ^ 1 ≤ specialize_first_variable := by
      have h := h_mem_1934 P hP'
      have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ specialize_first_variable := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ specialize_first_variable)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.prime_power_reduction P hSp 1 with h_loc_19799
    have hrd : ∀ a, w.pow_100 P 1 a = ρ a := fun a => w.prime_power_sum_eq_sum_components hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.is_transcendence_basis_sum_elim β j)) := by
      obtain ⟨j, hj⟩ := w.exists_unit_basis_image hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, h_arg_10905, lie_bracket_eq_zero_of_ne⟩ := uniform_residue_of_unit_coordinate (w.is_transcendence_basis_sum_elim β) hXY ρ hρ hm₁ h_loc_22842
    have h_ne_zero_1000 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_loc_15050 : (0 : ℝ) < specialize_first_variable := by exact_mod_cast h_lt_578
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : local_component_lifting S = (S ^ 20)⁻¹ := by unfold local_component_lifting; rw [inv_pow]
    have h_loc_542 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [h_loc_542, div_le_iff₀ h_ne_zero_1000]
      have h := h_mem_1198 P hP'
      have hlo_139 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have h_loc_11995 : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have h_loc_14536 : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) hlo_139
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / specialize_first_variable ≤ (S ^ 20)⁻¹ / 4 := by
      rw [h_loc_542, div_le_iff₀ h_loc_15050]
      have h := h_mem_1934 P hP'
      have frame_endpoint_sub_ne_zero : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (specialize_first_variable : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_ne_zero_1000]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.elliptic_relation_descent
      have h_loc_24931 : (S ^ 20)⁻¹ / 2 * ((specialize_first_variable : ℝ) * S ^ 40) = (specialize_first_variable : ℝ) * S ^ 20 / 2 := by
        field_simp
      have h_loc_4145 : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have frame_endpoint_sub_ne_zero : S ^ 20 = S * S ^ 19 := by ring
      have h_loc_19667 : 24 * S ≤ S ^ 20 := by rw [frame_endpoint_sub_ne_zero]; nlinarith
      have := mul_le_mul_of_nonneg_left h_loc_12102 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (specialize_first_variable : ℝ) ≤ 12 * S * specialize_first_variable := by gcongr
        _ ≤ (specialize_first_variable : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← h_loc_24931]; exact this
    have hτ : thi_100 (fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (translate_coordinates (w.is_transcendence_basis_sum_elim β) (X ω) (6 * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (Y ω))))) +
        thi_100 (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (Y ω))) + 12 * Fintype.card w.D * (specialize_first_variable : ℝ) / q₁ ≤ local_component_lifting S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := uniform_prime_power_residue (w.is_transcendence_basis_sum_elim β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold FlatUltrafilterModel.prime_power_residue_condition_1
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have h_loc_20603 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_loc_21088 : (1 : ℝ) ≤ iterated_ratio_closure ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * iterated_ratio_closure ^ c₂ ≤ G := by
    have h1 : l * iterated_ratio_closure ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_le_8712 hlo_200.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_loc_7240
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 hlo_200.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_loc_14014 := FlatUltrafilterModel.local_integer_observable_estimate hreg h_loc_18101 int_109 hV₂ h_loc_10566 hst hind hB he h_loc_7251
  refine h_loc_14014.mono ?_ ?_
  · have h_loc_23704 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * iterated_ratio_closure ^ c₂ := le_trans h_loc_23704 (le_mul_of_one_le_right hlo_200.le h_loc_21088)
    have h2 : l * iterated_ratio_closure ^ c₂ * 2 ≤ l * iterated_ratio_closure ^ c₂ * iterated_ratio_closure := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * iterated_ratio_closure ^ (c₂ + 1) = l * iterated_ratio_closure ^ c₂ * iterated_ratio_closure := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end com_125.Field.Quantitative_1
