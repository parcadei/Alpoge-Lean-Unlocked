module
public import P.ErrorBoundTransform_M77087
public import P.ExistsPrimeMeasureExponent_M27821
public import P.PrimePowerLiftConditionReindex_M10292
public import P.RationalScaleSumEstimate_M05123
public import P.PrimeWeightBoundOfUniformEstimate_M90708
public import P.PrimeWeightScaleBound_M99648
public import P.UniformizationOfEncodingBounds_M64431
public import P.EvalWeightedHomogeneousScale_M70872
public import P.UniformSingleCoordinate_M19535
public import P.LogScaleTwoSidedBound_M21826
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ObservableRelationPrimePowerZeroOne_M31879

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

set_option maxHeartbeats 800000 in
theorem exists_integral_scale_exponent : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    UltrafilterScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => f μ / l.toNNReal) (fun _ => q₀) B e →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => error_bound_transform k f μ / l.toNNReal) (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c)
      (e + 10 / S) := by
  obtain ⟨bounded_projection_weight, hW⟩ := exists_prime_measure_exponent
  refine ⟨bounded_projection_weight + 1, ?_⟩
  intro w ω S G L l B e k b q q₀ _ _ f hreg hL2 hLc h_le_6265 h_le_110 h_le_8160 exc_100 hfm hfl hfμ pairing_sub_left hPl prime_measure_eq_4 h_le_3510 h_le_4639 h_loc_16624
    hbq h_loc_3603 hB he hq₀ h_mem_195 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => error_bound_transform k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - error_bound_transform k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1
  have eva_108 : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := eva_108
  have level_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_le_8160
  have h_loc_2500 : (7 : ℝ) ≤ P₀ := by
    have h1 := hPl P₀ hP₀
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    linarith
  have hb2 : 2 ≤ b := by
    have h1 := h_le_4639 P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have tangent_size_one_of_height_axioms : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have h_le_4076 : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := h_le_4076.2; omega⟩
  have h_loc_3728 : L ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero bounded_projection_weight)) hLc
  have h_le_1176 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have h_measurable_2 : Measurable a₀ := hfm.div_const _
  have h_le_4811 : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set h_loc_19327 : characteristic_locus → ZMod q := L' ()
  have h_lt_325 : siegel_uniformization_1 h_loc_19327 := siegel_uniformization_comp_equiv hL' (Equiv.funUnique Unit (ZMod q))
  obtain ⟨X, Y, hXY, hm⟩ := exists_uniform_residue_split (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) h_le_4076.1 hbq hq₀ rfl h_lt_325
  have h_loc_20584 : siegel_uniformization_1 fun o (_ : Unit) => X o := siegel_uniformization_comp_equiv (siegel_uniformization_fst_of_prod_1 hXY) (Equiv.funUnique Unit (ZMod q₀)).symm
  have h_cont_93 := h_mem_195 (fun _ => X) h_loc_20584
  obtain ⟨y, f₀, hy, hf₀, h_arg_8426, h_arg_7901⟩ : ∃ (y : w.A.M.F) (f₀ : Nat.Primes → ℝ), IsRat w.d y (100 * L ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ 1), modular_event_bound (local_component_lifting S) E (exists_uniform_adjoint_residual_bound X) →
        dist (w.A.map_105 P y) (w.indicator_transform_at_six P a₀ (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have h_loc_1410 : prime_family_estimate ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₀) := by
      refine ⟨fun P _ => ⟨fun _ => profile_sequence_bound h_measurable_2 ⟨1, h_le_4811⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [profile_sequence, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast h_le_4811 μ
          linarith
        · simp only [profile_sequence, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := h_le_110 P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have h_loc_7287 : EncodingSizeBounds ω S 1 (fun (_ : Unit) => q₀) := by
      have h_le_8353 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have h_loc_15172 : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have tan_101 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log tan_101 (by exact_mod_cast h_loc_15172)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h2 := RealLogarithm_5.two_mul_fourth_root_le_self         (S := S) (by linarith)
        linarith
      · have h1 := h_le_4639 P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast h_le_8353
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have adj_101 := uniformization_of_encoding_bounds (by linarith) h_loc_1410 h_loc_7287 h_loc_20584
    have nonvanishing_on_closed_ball_of_frequently := FlatUltrafilterModel.prime_weight_estimate_1.prime_weight_bound_of_uniform_estimate hreg adj_101 (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) h_cont_93 (ν := Real.sqrt L)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [FlatUltrafilterModel.cone_unit_eq]
        have h_loc_1940 : siegel_uniformization_1 (E ()) := siegel_uniformization_comp_equiv hE (Equiv.funUnique Unit _)
        rw [w.cone_eq_indicator_transform (h_le_1176 P hP) h_measurable_2 ⟨1, h_le_4811⟩ h_loc_1940]
        exact le_trans (w.indicator_transform_le_sqrt_log P h_measurable_2 h_le_4811 (PrimeAverages.uniformization_reduce h_loc_1940 Nat.one_pos))
          (Real.sqrt_le_sqrt (h_le_110 P hP)))
    obtain ⟨y, f₀, hy, hf₀, h_arg_8426, h_arg_7901⟩ := nonvanishing_on_closed_ball_of_frequently.mono (RealLogarithm_5.log_scale_two_sided_bound hS hL2 h_le_6265) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, h_arg_8426, fun P hP E hE => ?_⟩
    have h := h_arg_7901 P hP (fun _ => E) (constant_family_bound hE)
    rw [FlatUltrafilterModel.cone_unit_eq] at h
    dsimp only at h
    rwa [w.cone_eq_indicator_transform (h_le_1176 P hP) h_measurable_2 ⟨1, h_le_4811⟩ hE.1] at h
  have h_le_1890 : ∀ P ∈ ω.S, ∃ E E₀ : characteristic_locus → ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 (exi_114 E E₀) ∧
      Indep E₀ (exi_114 (exists_uniform_adjoint_residual_bound h_loc_19327) E) ∧ modular_event_bound (local_component_lifting S) E (exists_uniform_adjoint_residual_bound h_loc_19327) ∧ modular_event_bound (local_component_lifting S) E₀ (exists_uniform_adjoint_residual_bound Y) ∧
      ∀ v : ℕ, v < k → modular_event_bound (local_component_lifting S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun o => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPb := h_le_4639 P hP
    have h_loc_23343 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb
    have ultrafilter_prime_weight : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : L ^ 2 ≤ l ^ 2 := by
        have : L ≤ l := le_trans h_loc_3728 (le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_le_8160)
        gcongr
      nlinarith [h_le_3510, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by linarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hP0) (by positivity : (0:ℝ) < S ^ 21)]
    have hm1 : ((P : ℕ) ^ 1 : ℕ) = (P : ℕ) := pow_one _
    have h_le_4907 := RealLogarithm_5.matrix_ratio_le_inv_pow (S := S) (k := 0) (by linarith) hP0 hPb (by linarith) le_rfl
    have h_loc_11977 := RealLogarithm_5.matrix_ratio_le_inv_pow (S := S) (by linarith) hP0 hPb ultrafilter_prime_weight (Nat.cast_nonneg k)
    refine ⟨E, E₀, h1, h2, ⟨siegel_uniformization_fst_of_prod_1 h1, ?_⟩, ⟨uniformization_right h1, ?_⟩, fun v wed_100 => ⟨?_, ?_⟩⟩
    · refine le_trans h3 (le_trans ?_ h_le_4907)
      push_cast [hm1]
      rw [div_le_div_iff₀ (by positivity) analytic_polynomial_condition_of_special_linear]
      nlinarith
    · refine le_trans h4 (le_trans ?_ h_le_4907)
      push_cast [hm1]
      rw [div_le_div_iff_of_pos_right analytic_polynomial_condition_of_special_linear]
      nlinarith
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact siegel_uniformization_fst_of_prod_1 (siegel_uniformization_comp_equiv h1 e)
    · refine le_trans (h5 v wed_100.le) (le_trans ?_ h_loc_11977)
      push_cast [hm1]
      exact le_rfl
  obtain ⟨u, g, hu, hg, has_independent_restrictions, hgm⟩ := hW w ω S G L l B (e + 1 / S) (100 * L ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y y f₀
    hreg hL2 (RealLogarithm_5.pow_le_of_succ_pow_le (by linarith) hLc) h_le_6265 h_le_110 h_le_8160 exc_100 hfm hfl hfμ pairing_sub_left hPl prime_measure_eq_4 h_le_3510
    (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q)) h_loc_3603)
    hB (by have := RealLogarithm_5.one_div_le_inv_sqrt (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ h_arg_8426 h_arg_7901 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := h_le_1890 P hP
      exact ⟨E, E₀, h1, h5⟩)
  have h_loc_16439 : Loc (exists_uniform_adjoint_residual_bound h_loc_19327) := by
    obtain ⟨I, hI⟩ := h_lt_325.1
    exact ⟨I, fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, hI h]⟩
  have h_loc_16644 : Loc (exists_uniform_adjoint_residual_bound Y) := by
    obtain ⟨I, hI⟩ := (uniformization_right hXY).1
    exact ⟨I, fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, hI h]⟩
  have h_le_7631 : ∀ μ, error_bound_transform k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have norm_pairing_le_of_orthogonal : Measurable (error_bound_transform k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have h_measurable_17 : Measurable a₁ := norm_pairing_le_of_orthogonal.div_const _
  have h_measurable_8 : Measurable a₂ := (hfm.sub norm_pairing_le_of_orthogonal).div_const _
  have h_le_7044 : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (h_le_7631 μ) bot_le) (h_le_4811 μ)
  have h_le_1726 : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (h_le_4811 μ)
  choose LieSupportProjector h_arg_11426 hp1 hp2 hp3 h_le_3848 five_le_prime_1 using h_le_1890
  set paired_coordinate_map_2 : Unit ⊕ Unit → characteristic_locus → ℤ := Sum.elim (fun _ => exists_uniform_adjoint_residual_bound h_loc_19327) (fun _ => exists_uniform_adjoint_residual_bound Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => LieSupportProjector P hP) (fun _ => h_arg_11426 P hP) else fun _ _ => 0 with double_block_equiv_1
  have polynomial_relation_iff : SublatticeShiftAndTailConditions ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₂) P)) paired_coordinate_map_2 := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact h_loc_16439
      | inr _ => exact h_loc_16644
    · simp; linarith
    · cases α with
      | inl _ => exact profile_sequence_bound h_measurable_17 ⟨1, h_le_7044⟩
      | inr _ => exact profile_sequence_bound h_measurable_8 ⟨1, h_le_1726⟩
    · have h1 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (profile_sequence γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
        by_cases hm0 : m = 0
        · simp only [profile_sequence, hm0, if_true]
          have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
          linarith
        · simp only [profile_sequence, hm0, if_false]
          simp; linarith
      cases α with
      | inl _ => exact h1 a₁ h_le_7044 m μ
      | inr _ => exact h1 a₂ h_le_1726 m μ
    · have := h_le_110 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => LieSupportProjector P hP) (fun _ => h_arg_11426 P hP), residue_condition_sum (hp3 P hP) (h_le_3848 P hP) (hp1 P hP)⟩
  have pol_110 : SublatticeShiftAndTailConditions ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₁) (fun _ => exists_uniform_adjoint_residual_bound h_loc_19327) := by
    refine ⟨fun _ => h_loc_16439, ?_, fun P hP => ⟨fun _ => profile_sequence_bound h_measurable_17 ⟨1, h_le_7044⟩, fun _ m μ => ?_, ?_,
      ⟨fun _ => LieSupportProjector P hP, constant_family_bound (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · by_cases hm0 : m = 0
      · simp only [profile_sequence, hm0, if_true]
        have : (a₁ μ : ℝ) ≤ 1 := by exact_mod_cast h_le_7044 μ
        linarith
      · simp only [profile_sequence, hm0, if_false]
        simp; linarith
    · have := h_le_110 P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have h_le_1131 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have double_block_equiv_1 : ∀ P ∈ ω.S, prime_power_residue_condition_1 (4 * local_component_lifting S) (E2 P) paired_coordinate_map_2 := by
    intro P hP
    have h := residue_condition_sum (hp3 P hP) (h_le_3848 P hP) (hp1 P hP)
    show prime_power_residue_condition_1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => LieSupportProjector P hP) (fun _ => h_arg_11426 P hP) else fun _ _ => 0) paired_coordinate_map_2
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have h_loc_3732 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.A.map_105 P u)
      (w.homogeneous_mem_span_of_degree_gt P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (LieSupportProjector P hP) (h_arg_11426 P hP) (hp1 P hP) (five_le_prime_1 P hP)
    show dist _ (w.homogeneous_mem_span_of_degree_gt P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => LieSupportProjector P hP) (fun _ => h_arg_11426 P hP) else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, FlatUltrafilterModel.two_component_family_eq_cone_add]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.cone_eq_indicator_transform (h_le_1176 P hP) h_measurable_17 ⟨1, h_le_7044⟩ (siegel_uniformization_fst_of_prod_1 (hp1 P hP)),
      w.cone_eq_indicator_transform (h_le_1176 P hP) h_measurable_8 ⟨1, h_le_1726⟩ (uniformization_right (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have h_loc_456 : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_le_4514 : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have h_le_646 : 0 ≤ Real.log Q := Real.log_nonneg h_loc_3705
  have h_loc_2990 : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) h_loc_3603
  have h_le_6844 := RealLogarithm_5.two_mul_fourth_root_le_self (S := S) (by linarith)
  have h_le_8370 : L ^ bounded_projection_weight ≤ S := RealLogarithm_5.pow_le_of_succ_pow_le (by linarith) hLc
  have h_le_1076 : 1 ≤ L ^ bounded_projection_weight := one_le_pow₀ (by linarith)
  have h_loc_7240 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_le_8160
  have h_integrable_74 : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have h_loc_22635 : ∫ μ, (error_bound_transform k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (error_bound_transform k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast h_le_7631 μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (pairing_sub_left μ h0)
        have h3 := h_le_7631 μ
        rw [h0] at h3
        have h2 : error_bound_transform k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (error_bound_transform k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (error_bound_transform k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have h_loc_19016 : 2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_19016 h_le_646
    have h2 := mul_le_mul_of_nonneg_right h_loc_2990 (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left h_le_6844 (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have h_ne_zero_1238 : B + Real.log Q * (2 * (∫ μ, (error_bound_transform k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ bounded_projection_weight ≤ 4 * G := by
    have h2 : l * L ^ bounded_projection_weight ≤ l * S := mul_le_mul_of_nonneg_left h_le_8370 (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h_loc_7240 (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1)),
      prime_power_residue_condition_1 (local_component_lifting S) (Sum.elim E E') (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound h_loc_19327) (fun _ => exists_uniform_adjoint_residual_bound Y)) ∧
        Indep (fun o α => E' α o) (exi_114 (fun o (_ : Unit) => exists_uniform_adjoint_residual_bound h_loc_19327 o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => LieSupportProjector P hP, fun _ => h_arg_11426 P hP, residue_condition_sum (hp3 P hP) (h_le_3848 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : exists_uniform_adjoint_residual_bound h_loc_19327 o = exists_uniform_adjoint_residual_bound h_loc_19327 o' := congrArg Prod.fst h
      have h2 : LieSupportProjector P hP o = LieSupportProjector P hP o' := congrArg Prod.snd h
      simp only [exi_114, h1, h2]
  have h_loc_8553 := w.rational_scale_sum_estimate hreg polynomial_relation_iff hu le_rfl E2 double_block_equiv_1 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) h_loc_3732
  have h_loc_14014 := FlatUltrafilterModel.prime_weight_estimate_1.drop (a := fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => profile_sequence a₂) (V := fun _ => exists_uniform_adjoint_residual_bound h_loc_19327) (V' := fun _ => exists_uniform_adjoint_residual_bound Y)
    hreg polynomial_relation_iff pol_110 hind h_ne_zero_1238 (by linarith) h_loc_8553
  have hV : (fun α => exists_uniform_adjoint_residual_bound (L' α)) = fun (_ : Unit) => exists_uniform_adjoint_residual_bound h_loc_19327 := by
    funext α
    rfl
  rw [hV]
  refine h_loc_14014.mono ?_ ?_
  · have h_loc_23704 : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) h_le_8160
    have hA : l ≤ l * L ^ bounded_projection_weight := le_mul_of_one_le_right (by linarith) h_le_1076
    have submodule_independence := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * L ^ bounded_projection_weight)
    rw [pow_succ L bounded_projection_weight]
    have finite_module_eq : l * (L ^ bounded_projection_weight * L) = l * L ^ bounded_projection_weight * L := by ring
    rw [finite_module_eq]
    linarith
  · exact le_of_eq (by ring)

end com_125
