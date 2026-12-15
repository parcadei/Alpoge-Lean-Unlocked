module
public import P.ValuativeScaleFamily_M41321
public import P.PrimeLeScale_M83041
public import P.InvariantSiegelFamilyEstimate_M27458
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.FamilyBoundComponent_M17937

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisMeasure_7

variable {w : FlatUltrafilterModel L} {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}
  {s : κ → PadicComplexValuation L → ℝ}

theorem scale_separation_estimates_1 (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset ∧ 100 ≤ w.extension_set_of_finset ∧ w.extension_set_of_finset ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, h_mem_374⟩ := h.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  exact ⟨(one_le_pow₀ pol_110).trans hW.2.2.1, w.card_domain_le_bound, w.radial_contraction.hundred, h_mem_374.2.2⟩

theorem card_sq_le_scale (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, h_le_6417, h_loc_5015, normalizer_reduction_1⟩ := scale_separation_estimates_1 h
  have coefficient_norm_4 : (1 : ℝ) ≤ w.extension_set_of_finset := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨h_le_6417.trans ((le_self_pow₀ coefficient_norm_4 (by norm_num)).trans normalizer_reduction_1), ?_⟩
  have h_loc_9582 : (100 : ℝ) ≤ w.extension_set_of_finset ^ 8 := h_loc_5015.trans (le_self_pow₀ coefficient_norm_4 (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.extension_set_of_finset ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio h_le_6417 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.extension_set_of_finset ^ 2 * w.extension_set_of_finset ^ 8 :=
        mul_le_mul h2 h_loc_9582 (by norm_num) (by positivity)
    _ = w.extension_set_of_finset ^ 10 := by ring
    _ ≤ sc.T := normalizer_reduction_1

theorem index_product_le_rpow (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) :
    (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, h_le_6417, h_loc_5015, normalizer_reduction_1⟩ := scale_separation_estimates_1 h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by norm_num) h_loc_5015 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.card_eq_finrank_1]
    have h_lt_325 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
    have hc : w.extension_set_of_finset = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_325]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := h_le_6417
      _ = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) normalizer_reduction_1 (by norm_num)
  exact h.card_local_family_le hT hd (ScaleParameters.ultrascale_basic_bounds_1 sc).2.2

end GaloisMeasure_7

theorem replicated_valuation_estimate :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (natural_cutoff (place_index p) (ball_scale_1 g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨h_le_1699, -, -, -⟩ := GaloisMeasure_7.scale_separation_estimates_1 h
  obtain ⟨h_loc_24193, -⟩ := GaloisMeasure_7.card_sq_le_scale h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  set B : ℝ := g.β * sc.T with hB
  have h_loc_17789 : sc.T ≤ B := le_mul_of_one_le_left (by linarith) h_le_1699
  have h_le_7586 : g.β ≤ B := le_mul_of_one_le_right h_ne_zero_1056.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_loc_15222 : d ≤ B := h_loc_24193.trans h_loc_17789
  have hP : ((place_index p : ℕ) : ℝ) ≤ sc.T := h.prime_le_scale p hp
  have hP2 : 2 ≤ place_index p := (p.1.P).2.two_le
  have hx : 1 < ball_scale_1 g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨h_ne_zero_1114, h_loc_18037, -⟩ := discretization_index_spec hP2 hx
  set G := discretization_index (place_index p) (ball_scale_1 g sc.T) with hG
  have continuous_matrix_eq : (1 : ℝ) ≤ G := hx.le.trans h_ne_zero_1114
  have hne_106 : (0 : ℝ) < G := by linarith
  have h_le_2615 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((place_index p : ℕ) : ℝ) * ball_scale_1 g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans h_loc_17789) le_rfl (by unfold ball_scale_1; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(ScaleParameters.ultrascale_basic_bounds_1 sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have uniform_point_valuation_bound : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have h_loc_19914 : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul h_loc_15222 h_le_7586 h_ne_zero_1056.le hB0.le
    nlinarith
  have h_le_4907 : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr h_ne_zero_1056.le).trans hτ
  refine ⟨?_, ?_⟩
  · have h_lt_359 : ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ sc.n α) =
        scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n := by
      have form_nonneg_of_mem : sc.n ≠ 0 := by have := sc.one_le_parameter; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [place_coordinate_index, form_nonneg_of_mem, ball_index_weight, hm]
    rw [h_lt_359]
    have hb := (discretization_power_mul_le (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n).2
    simp only [scale_index, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set coordinate_images_linear_independent : ℝ := (scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) sc.n : ℝ) with h_arg_13763
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ hne_106.le h_le_2615 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ continuous_matrix_eq (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have hlo_102 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul h_loc_19914 h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) uniform_point_valuation_bound]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have h_loc_763 : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ coordinate_images_linear_independent := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ coordinate_images_linear_independent * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((natural_cutoff (place_index p) (ball_scale_1 g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [natural_cutoff, scale_index, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (coordinate_images_linear_independent / 4) := mul_le_mul hτ (by linarith) (by positivity) h_le_4907
      _ = U.sc₂.τ * coordinate_images_linear_independent / 4 := by ring
  · rw [U.place_context_eq p hp, ← hG]
    have hlo_102 : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul h_loc_19914 h_le_2615 hne_106.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) h_le_4907
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem exists_uniform_rank_one_constants :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps,
      (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.hundred_le_thirtieth_power; positivity
  linarith [GaloisMeasure_7.index_product_le_rpow h]

open Classical in
theorem rank_one_family_bound :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989;
      isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.h_arg_7989
  obtain ⟨-, h_loc_16052⟩ := GaloisMeasure_7.card_sq_le_scale h
  obtain ⟨⟨-, hn₂, -, h_loc_1239, -⟩, -⟩ := U.inner
  have hX : siegel_uniformization_1 (fun t γ => U.lv.normalization_eq γ t) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun t γ => U.lv.normalization_eq γ t) (E' := fun t α => V α t) U.lv.local_measure_condition_8
  have hγ : ∀ γ, siegel_uniformization_1 (U.lv.normalization_eq γ) := (joint_iff_marginals_and_independence.mp hX).1
  rw [(FiltrationBreakpoints.Inv_100.invariant_siegel_family_estimate_1 U.lv.Λ U.lv.normalization_eq hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  obtain ⟨-, h_loc_2689, -⟩ := ScaleParameters.ultrascale_basic_bounds_1 sc
  have h_le_8807 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.log_bound_eq h_le_8807 (by linarith)
    nlinarith
  calc ∑ γ, isi_100 (U.lv.Λ.part γ (U.lv.normalization_eq γ)) ^ 2 ≤ ∑ h_arg_7046 : local_coordinate_family κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.norm_sq_eq_step_sum γ (U.lv.normalization_eq γ) (hγ γ)
        rw [hn₂, h_loc_1239] at this
        linarith
    _ = (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := GaloisMeasure_7.index_product_le_rpow h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition
