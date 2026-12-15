module
public import P.ErrorBoundTransform_M77087
public import P.ScaleProfileNonneg_M29798
public import P.PrimeIntervalDifferenceBound_M36015
public import P.PrimeIntervalScaleBound_M99365
public import P.PrimeLocalMeanSquareBound_M36564
public import P.SmallShiftDisagreementBound_M03986
public import P.LocalIntegerObservableEstimate_M16909
public import P.ExistsUniformResidueParameters_M81759
public import P.ProfileBoundOfMeasurableBounded_M69371

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.ultrafilter_extension_scale_bound (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    UltrafilterScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * scale_profile_1 η (μ / l)).toNNReal) ∧
      w.BaseChangeCompatibility ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := FlatUltrafilterModel.exists_uniform_residue_parameters c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL special_linear hPL hLc h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212 h_le_7100 hl hP h_mem_1198 h_loc_6669 dedekind_valuation h_loc_20672 h
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1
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
  obtain ⟨X, hX, -⟩ := exists_independent_subset_rank_bound (ZMod q₁) (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := exists_independent_subset_rank_bound (ZMod specialize_first_variable) hX.1
  have hXY : siegel_uniformization_1 (exi_114 X Y) := uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩
  have h_mem_1883 : ∀ P ∈ ω.S, ∃ h_arg_3832 γ₂ : ℝ → ℝ≥0, Measurable h_arg_3832 ∧ Measurable γ₂ ∧ (∀ μ, (h_arg_3832 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_arg_3832 μ - PrimeLocalAnalysis.exists_aeval_compatible_specialization η l = PrimeLocalAnalysis.exists_bounded_degree_map η l μ) ∧
      ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
        int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.weighted_residue_function P h_arg_3832 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.weighted_residue_function P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.prime_interval_scale_bound (hP P hP').1 (w.exists_int_of_linear_tests.1 P) hη h_le_7212 hl (hP P hP').2 h_loc_6669 dedekind_valuation h_loc_20672
  choose! h_arg_3832 γ₂ hγ using h_mem_1883
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => mat_100 (P : ℕ) (h_arg_3832 P) μ / l.toNNReal) else 0
    with h_arg_5757
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => mat_100 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with h_arg_11927
  have h_loc_24901 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (mat_100 (P : ℕ) γ) := by
    intro P γ h_le_3720
    unfold mat_100
    rw [w.exists_int_of_linear_tests.1 P]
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
    exact prime_interval_difference_bound (w.exists_int_of_linear_tests.1 P) hη h_le_7212 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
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
                 (fun v => l.toNNReal • w.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.indicator_transform_at_six P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.indicator_transform_at_six P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨h_loc_529, h_loc_6888, h_le_5256, h2b, -, h_loc_11649⟩ := hγ P hP'
    obtain ⟨mul_vec_mem, h_arg_5034⟩ := h_loc_1352 P _ h_loc_529 h_le_5256
    obtain ⟨p2, h_arg_14811⟩ := h_loc_1352 P _ h_loc_6888 h2b
    have h_loc_7277 : siegel_uniformization_1 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [h_arg_5757, h_arg_11927, hP', if_true]
    rw [smul_metric_cone_box, w.prime_local_mean_square_bound (hP P hP').1 (w.exists_int_of_linear_tests.1 P) hlo_200 mul_vec_mem h_arg_5034 h_loc_7277,
      w.prime_local_mean_square_bound (hP P hP').1 (w.exists_int_of_linear_tests.1 P) hlo_200 p2 h_arg_14811 mem_subfield_of_algebraic_sequence]
    exact h_loc_11649 e₁ e₂ he
  have h_le_8712 : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_loc_7251 := hc₂ w ω S G L l η q₁ specialize_first_variable U X Y f g hreg hL special_linear hPL h_le_8712 h_loc_3728 h_loc_7240 h_loc_18329 h_arg_2115 h_arg_11980 hη h_le_7212 hl hP h_mem_1198
    h_mem_1934 h_loc_12102 hXY h_loc_6669 dedekind_valuation hfg h
  have h_loc_17299 : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_loc_17299
  have h_loc_18101 : EncodingSizeBounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_arg_11980, fun P hP' => ?_⟩
    have := h_mem_1198 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_6587 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', h_loc_3972⟩ := uniform_pair_iff.1 hXY
  have int_109 : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω) := by
    have h1 := (Indep.finite_polynomial_system_estimate hX' h_loc_3972 fun y : ZMod specialize_first_variable => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω := by
      funext ω
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω)) :=
    hXY.1.smooth_curve_pair_function fun ω ω' e => by
      simp only [exi_114, Prod.mk.injEq] at e
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, e.1, e.2]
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
      prime_power_residue_condition_1 (local_component_lifting S) (Sum.elim E E')
        (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) (fun _ => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω))) ∧
        Indep (fun o α => E' α o) (exi_114 (fun o (_ : Unit) => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω) o) (fun o α => E α o)) := by
    intro P hP'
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
    obtain ⟨E₆, E'', hu, hi, h_arg_10905, he''⟩ := exists_residue_pair hXY ((P : ℕ) ^ 1) hm₁ h_loc_22842
    obtain ⟨h_arg_10145, hu'', -⟩ := uniform_pair_iff.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with h_arg_9824
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have h_loc_20222 := Indep.finite_polynomial_system_estimate hu'' hi e
    set E₂ : characteristic_locus → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with h_loc_11752
    have h_loc_10928 : siegel_uniformization_1 E₂ := h_loc_20222.1
    have h_le_3520 : Indep E₂ (exi_114 (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) E₆) := h_loc_20222.2
    have hi₂ : Indep E₆ E₂ := (h_le_3520.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)).symm
    have hp : siegel_uniformization_1 (exi_114 E₆ E₂) := uniform_pair_iff.2 ⟨h_arg_10145, h_loc_10928, hi₂⟩
    let definable_formula_exists_arrays : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have double_le_scaled_pow : siegel_uniformization_1 (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := siegel_uniformization_comp_equiv hp definable_formula_exists_arrays
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have h_ne_zero_1000 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_loc_15050 : (0 : ℝ) < specialize_first_variable := by exact_mod_cast h_lt_578
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : local_component_lifting S = (S ^ 20)⁻¹ := by unfold local_component_lifting; rw [inv_pow]
    have h_loc_542 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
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
    have b₃ : 12 * (specialize_first_variable : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_ne_zero_1000]
      have h_loc_24931 : (S ^ 20)⁻¹ / 2 * ((specialize_first_variable : ℝ) * S ^ 40) = (specialize_first_variable : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h_loc_12102 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have h_loc_19667 : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have h_loc_22634 : thi_100 (fun o => E₆ o ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 6 * exists_uniform_adjoint_residual_bound Y ω)) o) ≤ local_component_lifting S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have h_loc_3883 : thi_100 (fun o => E₂ o ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω)) o) ≤ local_component_lifting S := by
      have exc_100 := small_shift_disagreement_bound (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have h_lt_332 : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [h_arg_9824, ZMod.coe_unitOfCoprime]
      have h_loc_11302 : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [h_loc_11752, h_lt_332]
      have h_loc_9299 : (valuation_of_directional_difference X fun ω => 2 * exists_uniform_adjoint_residual_bound Y ω) = valuation_of_directional_difference X fun ω => ((2 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound Y ω := by
        simp
      rw [h_loc_11302, h_loc_9299]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨double_le_scaled_pow, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact h_loc_22634
      | inr _ => exact h_loc_3883
    · refine h_le_3520.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [exi_114, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have h_loc_20603 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_loc_21088 : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_le_8712 hlo_200.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_loc_7240
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 hlo_200.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_loc_14014 := FlatUltrafilterModel.local_integer_observable_estimate hreg h_loc_18101 int_109 hV₂ h_loc_10566 hst hind hB he h_loc_7251
  refine h_loc_14014.mono' ?_ ?_
  · have h_loc_23704 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans h_loc_23704 (le_mul_of_one_le_right hlo_200.le h_loc_21088)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end com_125
