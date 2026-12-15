module
public import P.MeasureParameterBounds_M06398
public import P.MeasurableIndexedTransform_M94669
public import P.EvalWeightedHomogeneousScale_M70872
public import P.PrimeConeSummability_M03058
public import P.LogWindowWeightEqZero_M24022
public import P.ProfileSequenceBound_M29175
public import P.ConjugateProjectorIntertwining_M38376
public import P.IterateAdd_M05351
public import P.MeasurableLogIntervalTerm_M74114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace com_125.LogarithmicBallEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def divided_difference_bound (g : FiniteSetWithZeroAndFinset) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def ball_scale_profile (g : FiniteSetWithZeroAndFinset) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  log_interval_term (fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.ball_scale_bound L / 2) (divided_difference_bound g L m (m * wd)) (divided_difference_bound g L m ((m : ℝ) ^ 2 * wd))

theorem ball_scale_profile_eq_zero_of_nonpos (g : FiniteSetWithZeroAndFinset) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    ball_scale_profile g L m ℓ wd μ = 0 := by
  simp [ball_scale_profile, log_interval_term, not_lt.mpr hμ]

theorem base_change_congr_modulus {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.BaseChangeCompatibility ω S n a q B e) : w.BaseChangeCompatibility ω S n a q' B e := by
  subst hq
  exact h

theorem uniform_comp_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E)
    (e : Γ ≃ Δ) : siegel_uniformization_1 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem base_change_of_prime_family {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (h_loc_2624 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.BaseChangeCompatibility ω S n s (fun p => q (h_loc_2624.symm p)) B e) :
    w.BaseChangeCompatibility ω S n (fun P x => s P (h_loc_2624 x)) q B e := by
  intro X hX
  have hX' : siegel_uniformization_1 (fun o (p : Fin A × Fin A) => X (h_loc_2624.symm p) o) :=
    uniform_comp_equiv hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) h_loc_2624)
  have h2 := (h (fun p => X (h_loc_2624.symm p)) hX').exists_integral_reindexing hst h_loc_2624.symm
  have hV : ((fun p => exists_uniform_adjoint_residual_bound (X (h_loc_2624.symm p))) ∘ h_loc_2624.symm.symm) = fun x => exists_uniform_adjoint_residual_bound (X x) := by
    funext x
    have key : ∀ y, y = x → exists_uniform_adjoint_residual_bound (X y) = exists_uniform_adjoint_residual_bound (X x) := by rintro y rfl; rfl
    exact key _ (h_loc_2624.symm_apply_apply x)
  have ha : (fun P => s P ∘ h_loc_2624.symm.symm) = fun P x => s P (h_loc_2624 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem divided_difference_scale_bounds {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    0 ≤ divided_difference_bound g L m (m * wd) ∧ divided_difference_bound g L m (m * wd) ≤ divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) ∧
      g.ball_scale_bound L / 2 * Real.exp (((divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have degree_budget : 0 < g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
    exact mul_pos g.beta_condition (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have ten_101 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have h_loc_18223 : g.ball_scale_bound L ≤ wd := by
    have := hR.half_le_step
    nlinarith
  have h_loc_20383 : 0 < wd := lt_of_lt_of_le degree_budget h_loc_18223
  have h_loc_21970 : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_loc_20383.le hm
  have h_lt_686 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this h_loc_20383.le
  have hM2 : g.ball_scale_bound L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.ball_scale_bound L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold divided_difference_bound
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold divided_difference_bound
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right h_lt_686 hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.ball_scale_bound L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.ball_scale_bound L / 2) := div_pos (by linarith) hj2
    have hfl : ((divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold divided_difference_bound
      exact Int.floor_le _
    have hρ : ((log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold log_scale_index
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have par_101 : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans par_101 (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.ball_scale_bound L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.ball_scale_bound L / 2 * Real.exp (((divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.ball_scale_bound L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem measurable_ball_scale_profile (g : FiniteSetWithZeroAndFinset) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (ball_scale_profile g L m ℓ wd) :=
  FiniteExponentialSum_1.measurable_log_interval_term_1 _ _ _ _ _ _

theorem projector_value_mem_unit_interval (A α : ℕ) (x : ℝ) : 0 ≤ conjugate_projector_intertwining A α x ∧ conjugate_projector_intertwining A α x ≤ 1 := by
  unfold conjugate_projector_intertwining
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem projector_zero (A α : ℕ) : conjugate_projector_intertwining A α 0 = 0 := by
  unfold conjugate_projector_intertwining
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem continuous_projector (A α : ℕ) : Continuous (conjugate_projector_intertwining A α) := by
  unfold conjugate_projector_intertwining
  fun_prop

theorem ball_scale_profile_nonneg (g : FiniteSetWithZeroAndFinset) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ ball_scale_profile g L m ℓ wd μ := by
  have he := scaled_error_lipschitz_cutoff (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold ball_scale_profile log_interval_term
  split_ifs
  · exact FiniteExponentialSum_1.log_window_weight_nonneg he (by norm_num) _ _ _
  · exact le_rfl

theorem ball_scale_profile_transform (g : FiniteSetWithZeroAndFinset) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    nonnegative_function_family_bound 1 (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_scale_profile g L m ℓ wd μ)).toNNReal) := by
  refine profile_sequence_bound ?_ ⟨1, fun μ => ?_⟩
  · exact ((continuous_projector _ _).measurable.comp (measurable_ball_scale_profile g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (projector_value_mem_unit_interval _ _ _).1]
    exact (projector_value_mem_unit_interval _ _ _).2

theorem ball_scale_weight_le_one (g : FiniteSetWithZeroAndFinset) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((profile_sequence (fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_scale_profile g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold profile_sequence
  split_ifs
  · rw [Real.coe_toNNReal _ (projector_value_mem_unit_interval _ _ _).1]
    exact (projector_value_mem_unit_interval _ _ _).2
  · simp

theorem ball_scale_profile_supported_in_pos_interval (g : FiniteSetWithZeroAndFinset) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, ball_scale_profile g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := scaled_error_lipschitz_cutoff (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.ball_scale_bound L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound; have := g.beta_condition; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = divided_difference_bound g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = divided_difference_bound g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold ball_scale_profile log_interval_term at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (FiniteExponentialSum_1.scaled_error_interval_estimate he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have h_loc_21736 : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at h_loc_21736
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have exh_100 : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [exh_100, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem measurable_ball_pair_weight (g : FiniteSetWithZeroAndFinset) (i₀ i₁ i : ℕ) : Measurable (g.ball_pair_weight i₀ i₁ i) := by
  unfold FiniteSetWithZeroAndFinset.ball_pair_weight
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc)
  · exact measurable_const

theorem ball_pair_weight_le (g : FiniteSetWithZeroAndFinset) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.ball_pair_weight i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold FiniteSetWithZeroAndFinset.ball_pair_weight
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem ball_pair_weight_support (g : FiniteSetWithZeroAndFinset) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.ball_pair_weight i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold FiniteSetWithZeroAndFinset.ball_pair_weight at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, h_le_4253⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero h_le_4253
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.beta_condition
    have hη := g.inv_sq_pos
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem ball_pair_weight_profile_bound (p : ℕ) [Fact p.Prime] (g : FiniteSetWithZeroAndFinset) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.subspace_comparison p 1 (profile_sequence fun μ => (conjugate_projector_intertwining (2 ^ h) α (ball_scale_profile g L m ℓ wd μ)).toNNReal) (g.ball_pair_weight i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (conjugate_projector_intertwining (2 ^ h) α (ball_scale_profile g L m ℓ wd μ) - g.ball_pair_weight i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := ball_scale_profile_supported_in_pos_interval g L m wd hm hℓ
  have hβ := g.beta_condition
  have hst := ball_scale_profile_transform g L m h ℓ wd α
  have key := bounded_measurable_profile_estimate p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => measurable_ball_pair_weight g i₀ i₁ i)
    (fun i μ => ⟨(ball_scale_weight_le_one g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (ball_pair_weight_le g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [profile_sequence, ite_true, Real.coe_toNNReal _ (projector_value_mem_unit_interval _ _ _).1]
  · intro i μ eva_108
    rcases eva_108 with eva_108 | eva_108
    · unfold profile_sequence at eva_108
      split_ifs at eva_108 with mul_vec_mem_kernel
      · have hφ : ball_scale_profile g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply eva_108
          show (conjugate_projector_intertwining (2 ^ h) α (ball_scale_profile g L m ℓ wd μ)).toNNReal = 0
          rw [h0, projector_zero]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl eva_108
    · obtain ⟨_, h1, h2⟩ := ball_pair_weight_support g i₀ i₁ i μ eva_108
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end com_125.LogarithmicBallEstimates
