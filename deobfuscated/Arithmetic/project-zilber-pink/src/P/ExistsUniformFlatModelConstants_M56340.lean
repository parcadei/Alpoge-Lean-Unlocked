module
public import P.GaloisScaleParameterTransfer_M77734
public import P.UltrafilterScaleData_M14558
public import P.ExistsConstantOfGaloisMeasure_M24888
public import P.FinitePrimeShiftEstimate_M08527
public import P.GaloisPrimeWeightMemUnitInterval_M19006
public import P.ModulusSquareScaleBounds_M74274
public import P.PrimeSumScaleBound_M17167

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field com_125.FinitePrimeSets com_125.Field.Quantitative_1.GaloisOrbits_1

set_option maxHeartbeats 800000 in
theorem exists_uniform_flat_model_constants (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L)
    (h_le_1259 : galois_number_field_condition_7 L) (hC : galois_measure_condition_2 L) (hR : galois_number_field_condition_4 L) (h_arg_4541 : galois_number_field_condition_6 L) :
    ∃ c c' block_matrix_complexity_bound cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : FlatUltrafilterModel L) (m : ℕ) (q₀ : Nat.Primes)
      (P : UltrafilterScaleData w c c' block_matrix_complexity_bound cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, galois_prime_weight L σ p * Real.log p *
          (prime_scale_1 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            prime_scale_1 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, nonvanishing_on_closed_ball_of_frequently⟩ := h_le_1259
  obtain ⟨block_matrix_complexity_bound, hineq⟩ := galois_scale_parameter_transfer L hH hC hR h_arg_4541
  obtain ⟨cH, h_cont_47⟩ := exists_constant_of_galois_measure L hH
  refine ⟨c, c', block_matrix_complexity_bound, cH, hc, 10 ^ 7 * ((c : ℝ) + block_matrix_complexity_bound + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, exists_common_period_mod_ideal, iA, is_term_binary_apply, F, infinite_place_bounds_1, matrix_comparison_of_local_data, hkle, h_loc_5101, h_le_8458, noe_100, h_analytic_40, h1, h0, h_loc_1265, h_monic_9, h_ne_zero_193, hFa, h_mono_14,
    h_loc_6618, hsum, hn, h_loc_21325⟩ := nonvanishing_on_closed_ball_of_frequently w m P.ℓ P.sc P.sc₁ P.g P.Lp P.exponent_le P.two_le_level P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.scale_bounds_1 P.scale_bounds P.extension_set_le P.parameter_eq P.ell_le_m P.length_pow_le P.scale_eq_4 P.logarithmic_bound_2 P.exp_growth_le
    P.pow_le_scale
  clear nonvanishing_on_closed_ball_of_frequently
  have par_101 : (2 : ℝ) ≤ m := P.two_le_level.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [par_101]
  have hβ := P.g.beta_condition
  have hη := P.g.inv_sq_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have parabolic_automorphism_and_mul_inv : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_loc_9470 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast h_loc_9470
  obtain ⟨map_zeta_ratio, h_le_3352, hZT, h_loc_24871, h_loc_19606, -, -, h_le_6760, h_le_363, -, h_le_4108, h_loc_10214, h_loc_24258, h_loc_2951, h_lt_289, -, h_ne_zero_180, h_mem_1331,
    h_loc_12435, h_le_1494, hlq, h_loc_15926, hY⟩ := modulus_square_scale_bounds P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_arg_7427
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_loc_306
  have h_le_8677 : 2 ≤ vr := P.two_le_exp_mul_eta
  set j₀ := β * vr with degree_budget
  set wd := j₀ * (m : ℝ) ^ c with h_loc_18223
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with int_109
  have h_loc_20383 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have adj_101 : 100 ≤ T := P.sc.hundred_le_thirtieth_power
  have h_le_2025 : (4 * Z) ^ Fintype.card w.D ≤ T := P.modulus_bound_pow_card_le_time
  have h_loc_13557 : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_growth_le
  have h_loc_18510 : 32 * (c : ℝ) * m ≤ Z := P.quadratic_size_bound
  have : NeZero P.representation_mem_of_pair := ⟨by omega⟩
  have h_le_6091 : 0 ≤ Real.log (P.representation_mem_of_pair : ℝ) := Real.log_nonneg (by exact_mod_cast h_loc_24258)
  obtain ⟨inv_height_bound_iff_mul_mem, hgq⟩ : ∃ inv_height_bound_iff_mul_mem : ℕ → ℕ, ∀ n, inv_height_bound_iff_mul_mem n + 1 = P.add_le_pow_add_succ n :=
    ⟨fun n => P.add_le_pow_add_succ n - 1, fun n => Nat.sub_add_cancel (P.sequence_pos n)⟩
  have h_loc_23712 : ∀ n, (↑(inv_height_bound_iff_mul_mem n) + 1 : ℝ) = (P.add_le_pow_add_succ n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨h_loc_13642, h_loc_24499, extension_size_le⟩ := flat_model_growth_bounds P hc
  have h_le_7367 : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((inv_height_bound_iff_mul_mem n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) h_loc_2951
    rw [hgq]; exact_mod_cast h_loc_10214 n hn
  have h_loc_10916 : w.finite_ball_scale_bound cH P.sc₁ P.g P.T' := by
    have h := P.admissible_aux_scale; unfold FlatUltrafilterModel.finite_ball_scale_bound AdmissibleScale at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hme_112 : ∀ α, Nonempty (w.InvariantPairApproximation P.sc₁ 1 (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) (P.g.ball_pair_weight (iA α) (is_term_binary_apply α))) := by
    intro α
    have hb := noe_100 α
    rw [← P.g.concatenate_eq_ball_pair_weight hb.2.2.2.2.2]
    refine h_cont_47 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.scale_le_aux) (by rw [P.e₁]; exact P.inv_aux_le_error) h_loc_10916
      (by rw [P.G₁]; exact P.beta_mul_aux_pow_le) (by rw [P.τ₁]; exact P.tau_le_inv_pow) (by rw [P.τ₁]; exact P.inv_beta_le_tau) _ _
      (ValuativeRankOneBounds.concatenate_intervals_bound_1 _ (fun i => ?_)) (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) ?_ ?_
    · rw [P.n₁]; unfold FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.modified_scale_le_pow _ hb.2.2.1
    · rw [P.T₁]; exact h_le_7367 _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.InvariantPairApproximation P.sc σ P.representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))) := by
    intro α
    have hb := noe_100 α
    rw [← (exists_common_period_mod_ideal α).concatenate_eq_measure_profile (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_cont_47 w σ P.sc P.g P.T' P.scale_le_aux P.inv_aux_le_error P.admissible_aux_scale P.beta_mul_aux_pow_le P.tau_le_inv_pow P.inv_beta_le_tau _ _
      (ValuativeRankOneBounds.concatenate_intervals_bound_1 _ (fun i => ?_)) (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) ?_ h_loc_2951
    · rw [P.n_eq]; unfold Tow_100.rank_one_bounds_1 Tow_100.linear_functional_bound_of_thresholds; dsimp only
      have := (exists_common_period_mod_ideal α).anti (Nat.zero_le i); have := hb.2.2.1; unfold Tow_100.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.modified_scale_product_le_pow
  have unit_scale_pair_approx := fun α => (hme_112 α).some
  have JB := fun α => (hJB α).some
  obtain ⟨h_loc_6093, h_loc_24806⟩ := h_loc_21325 1 σ P.representation_mem_of_pair inv_height_bound_iff_mul_mem P.scale_product_le_pow P.mul_log_base_le
    (fun α => by
      have hb := noe_100 α
      obtain ⟨hA1, hA2⟩ := P.indexed_scale_bounds (exists_common_period_mod_ideal α).n hb.2.2.1
      refine ⟨by rw [h_loc_23712]; exact hA1, ?_, by rw [h_loc_23712]; exact hA2⟩
      rw [hgq]; exact h_loc_10214 _ hb.2.2.1) unit_scale_pair_approx JB
  have htA : ∀ α, is_term_binary_apply α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (is_term_binary_apply α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_40 α
    linarith only [h2, h3, h4, h_loc_13557, ha0]
  have h_le_6135 : 4 * j₀ ≤ a := by
    have h_le_8390 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [par_101]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [h_le_8390, parabolic_automorphism_and_mul_inv]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, h_loc_18223]; ring
  have hD : ∀ α, IntegralTailHypotheses (r α) ((exists_common_period_mod_ideal α).n) (F α) (exists_common_period_mod_ideal α).real_scale_1 m c M j₀ vr a (vr * j₀) := fun α =>
    { half_le_radius := (noe_100 α).1
      r_le := (noe_100 α).2.1
      eventually_nonneg_1 := fun μ h => (h_ne_zero_193 α μ h).1
      mem_filtration_of_le_1 := fun μ h => (h_ne_zero_193 α μ h).2.trans (min_le_left _ _)
      mul_tail_le := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (h_ne_zero_193 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      tail_almost_antitone := hFa α
      monotone_on_mul_function := fun μ hμ μ' hμ' h => h_mono_14 α μ μ' hμ h
      measurable_1 := h_monic_9 α
      antitone_1 := measure_scale_antitone _
      majorant_nonneg := fun μ => (measure_scale_bounds _ μ).1
      le_of_maximal_lie_bound := fun μ => (measure_scale_bounds _ μ).2
      majorant_eq_zero_of_top_le := fun μ h => measure_scale_eq_zero_of_ge _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left h_le_6760 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [degree_budget]; ring
        linarith only [e1, e2, h])
      le_majorant_on_interval := fun μ h => h_loc_6618 α μ h.1 h.2
      threshold_pos := by positivity
      threshold_le_mul := by
        have e1 := mul_le_mul_of_nonneg_right (noe_100 α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, h_le_6135]
      logarithmic_bound_2 := by linarith only [h_le_8677]
      top_le := le_rfl }
  have h_lt_421 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have h_mem_1565 : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, h_arg_579⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have h_linIndep_45 : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (exists_common_period_mod_ideal α).real_scale_1 j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depth_nonneg_and_le (hD α) (div_pos (mul_pos (by linarith [(noe_100 α).1]) ha0) (h_lt_421 Q))
  have h_loc_1414 : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [h_arg_579]; split_ifs with h
    · exact Or.inr ⟨h, ((h_linIndep_45 α Q).2.trans (min_le_right _ _)).trans h_loc_1414⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [h_arg_579]; split_ifs
    exacts [(h_linIndep_45 α Q).1, le_rfl]
  have h_mem_1607 : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [h_arg_579]; split_ifs
    · have h := (h_linIndep_45 α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (noe_100 α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (h_lt_421 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (h_lt_421 Q).le
  have h_loc_15676 : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (is_term_binary_apply α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    sixteen_mul_top_le_mul_hi hc1 hm0 hmM ha0 (noe_100 α).2.1 (h_loc_1265 α).1 (h_analytic_40 α) hQ
  obtain ⟨p₀, hp₀⟩ := exists_place_over_exceptional_prime (L := L) P.ideal_factor_eq_one
  have hQs : ∀ Q ∈ P.Qs, Num_100 L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (is_term_binary_apply α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.mem_moduli_bounds Q hQ
    refine ⟨P.prime_power_window_1 Q hQ, fun h => ?_, by linarith only [hhi, h_le_3352], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, h_loc_19606]
    · have h_lt_382 := h_loc_15676 _ (h_loc_18510.trans hlo.le) α
      have : 0 ≤ β * Real.exp (is_term_binary_apply α * P.g.η) := by positivity
      linarith only [h_lt_382, this]
  have hPs : ∀ p ∈ galois_prime_places σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.extension_set_of_finset < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (is_term_binary_apply α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (mem_galois_prime_places σ S p).1 hp
    obtain ⟨h32, h_loc_22801⟩ := h_mem_1565 _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [h_loc_22801, map_zeta_ratio]) _).trans h_le_2025,
      h_loc_15676 _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.extension_set_of_finset ≤ ℓ := P.extension_set_le
      have spe_100 : ℓ ≤ m := P.ell_le_m
      linarith only [e2, spe_100, e1, h32]
    · have := (P.mem_moduli_bounds _ hmem).1; linarith only [this, h_loc_22801]
  have h_loc_23156 : ∀ α, inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (exists_common_period_mod_ideal α).n * P.v₁ :=
    fun α => by rw [hgq, P.factor_eq_prime_prod, P.modulus_eq_prod]
  have h_loc_3658 : ∀ α, P.representation_mem_of_pair = (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) * 2 ^ (P.e (2 * m) - P.e (exists_common_period_mod_ideal α).n) := fun α => by
    rw [hgq]; exact h_loc_13642 _ (noe_100 α).2.2.1
  have hu : ∀ α, T ^ block_matrix_complexity_bound * ((q₀ : ℕ) : ℝ) ^ ((((exists_common_period_mod_ideal α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (exists_common_period_mod_ideal α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.prime_power_scale_le _ (noe_100 α).2.2.1
  have hv₁ : T ^ block_matrix_complexity_bound ≤ (P.v₁ : ℝ) := by rw [P.eq_ceil_pow]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (block_matrix_complexity_bound * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.modulus_eq_prod]; exact P.scale_le_prod
  have coordinate_height_bound_one : (Fintype.card w.D : ℝ) * Real.log (P.representation_mem_of_pair : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.mul_log_base_le (by positivity)
  have h_le_7125 : ((m : ℝ) ^ c') ^ block_matrix_complexity_bound ≤ β := by rw [← pow_mul]; exact P.le_three_mul_of_two_le_genus
  have h_loc_23757 : 2 * (m : ℝ) ^ c' * a * Real.log (P.representation_mem_of_pair : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.exceptional_generator_bound
  have h_le_3917 : ∀ α, Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) ≤ Real.log (P.representation_mem_of_pair : ℝ) := fun α => by
    rw [h_loc_23712]; exact (extension_size_le _ (noe_100 α).2.2.1).2
  have h_le_6311 : ∀ α, 0 ≤ Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1 : ℝ) := fun α => by
    rw [h_loc_23712]; exact (extension_size_le _ (noe_100 α).2.2.1).1
  have h_ne_zero_134 : (0 : ℝ) ≤ ℓ := by linarith [P.two_le_level]
  have h_cont_3 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg h_ne_zero_134 c
  have hX2 : 0 ≤ 2 * a * Real.log (P.representation_mem_of_pair : ℝ) := mul_nonneg (by positivity) h_le_6091
  have h_loc_24232 : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) ≤ k * (2 * a * Real.log (P.representation_mem_of_pair : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.representation_mem_of_pair : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le) (h_le_3917 α) (h_le_6311 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le h_cont_3 : (0 : ℝ) ≤ a * ℓ ^ c)
    have spe_100 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) h_cont_3
    linarith only [e1, e2, spe_100, h_loc_24232, h_loc_23757]
  have h_loc_16078 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) h_cont_3 : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.representation_mem_of_pair : ℝ) := mul_nonneg (by positivity) h_le_6091
    have spe_100 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) h_cont_3
    linarith only [e1, e2, spe_100, h_loc_23757]
  have h_loc_16951 : β ≤ j₀ := by rw [degree_budget]; nlinarith only [h_le_8677, hβ]
  have h_mem_1336 : β ≤ a := by linarith only [h_loc_16951, h_le_6135, hβ]
  have h_le_2169 : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [adj_101])
    linarith only [this, h_mem_1336, ha0]
  have h_le_8116 : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left h_le_363 hβ.le
    linarith only [this, h_loc_13557, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.block_scale_bounds P.log_bound_6 σ q₀ p₀ hp₀
    P.ideal_factor_eq_one P.modulus_le_two_mul_pow (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.pow_le_scale) P.Lp exists_common_period_mod_ideal iA is_term_binary_apply
    P.filtration_mono P.exp_eta_le_discounted_base (fun α => (noe_100 α).2.2.2) h1 h0 (fun α => (noe_100 α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (exists_common_period_mod_ideal α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (exists_common_period_mod_ideal α).n)) P.v₁ (fun α => inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1)
    P.representation_mem_of_pair ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) h_loc_23156 h_loc_3658 hu hv₁ hN₀ coordinate_height_bound_one P.card_mul_quadratic_weight_le_time unit_scale_pair_approx JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ h_loc_6093 h_loc_24806 (one_le_pow₀ (by linarith)) h_le_7125 hDA h_loc_16078 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [par_101]))) (galois_prime_places σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => h_mem_1607 α p.1.P) (fun p => div_nonneg (by positivity) (h_lt_421 _).le) (2 * a) h_le_2169 h_le_8116
    (fun α => le_of_eq_of_le (h_analytic_40 α).symm (mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le))
  have h_loc_18102 : ∀ α, r α * a = P.g.β * Real.exp ((is_term_binary_apply α : ℝ) * P.g.η) := h_analytic_40
  simp only [← h_loc_18102, Fintype.card_fin] at hI
  let configuration_permutation_subgroup : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)).local_exponent_sum_sub_correction (r α * a) (s α Q) (Q : ℕ) +
    ((exists_common_period_mod_ideal α).rank_one_bounds_1 (iA α)).local_exponent_sum_sub_correction (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.extension_set_of_finset ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    block_matrix_complexity_bound * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * configuration_permutation_subgroup Q ≤
      (∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.extension_set_of_finset ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := sum_galois_prime_weight_eq w σ S configuration_permutation_subgroup
    have e2 := sum_galois_prime_weight_eq w σ S HH
    calc _ = ∑ p ∈ galois_prime_places σ S, w.log_place_weight p * configuration_permutation_subgroup p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ galois_prime_places σ S, w.log_place_weight p * HH p.1.P +
          k * (10 ^ 4 * w.extension_set_of_finset ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.modulus_eq_prod] at hI'
  let complex_function_space : Nat.Primes → ℝ := fun Q => prime_scale_1 ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    prime_scale_1 (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let real_coordinate_lift : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((exists_common_period_mod_ideal α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have h_loc_8506 : 0 ≤ infinite_place_bounds_1 := le_trans (div_nonneg hm0.le h_cont_3) h_loc_5101
  have h_loc_506 : infinite_place_bounds_1 * j₀ / wd ≤ 1 := place_bound_div_scaled_power_le_one hc par_101 (by positivity) h_le_8458
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * infinite_place_bounds_1 * a * (Real.log (Q : ℕ) * complex_function_space Q) - Real.log (Q : ℕ) * real_coordinate_lift Q ≤
      Real.log (Q : ℕ) * configuration_permutation_subgroup Q := by
    intro Q hQ
    have h_le_4308 : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (h_mem_1565 Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := period_window_bound exists_common_period_mod_ideal iA is_term_binary_apply P.filtration_mono (fun α => (noe_100 α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinite_place_bounds_1 := infinite_place_bounds_1)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_40 h_loc_20383 hm0 rfl h_loc_8506 h_loc_506 h_cont_3
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le; linarith only [e1])
                (by positivity) h_le_4308
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (h_loc_1265 α).1)
      (div_nonneg hβ.le (by linarith only [adj_101])) s
      (fun α Q' _ => by
        rw [h_arg_579]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have h_loc_20222 : ∀ Q : Nat.Primes, 0 ≤ galois_prime_weight L σ (Q : ℕ) ∧ galois_prime_weight L σ (Q : ℕ) ≤ 1 :=
    fun Q => galois_prime_weight_mem_unit_interval σ _
  have h_loc_10887 : (∑ α, r α) * infinite_place_bounds_1 * a * ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * complex_function_space Q -
      ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * real_coordinate_lift Q ≤
      ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * configuration_permutation_subgroup Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (h_loc_20222 Q).1
    calc _ = galois_prime_weight L σ (Q : ℕ) * ((∑ α, r α) * infinite_place_bounds_1 * a * (Real.log (Q : ℕ) * complex_function_space Q) -
          Real.log (Q : ℕ) * real_coordinate_lift Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h_loc_15115 : ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.extension_set_of_finset ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        block_matrix_complexity_bound * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (h_loc_20222 Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.log_scale_le_1
    gcongr
  have hX := weighted_prime_scale_difference_bound (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := galois_prime_weight L σ) (by positivity) (by linarith only [par_101]) (by positivity) (fun p => galois_prime_weight_mem_unit_interval σ p)
  obtain ⟨h_loc_8459, h_loc_10910⟩ := sum_log_div_prime_le_1 ⌈8 * (4 * (c : ℝ)) * m⌉₊ map_zeta_ratio
  have hS0 : ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (h_loc_20222 Q).2) ?_
    linarith only [h_loc_8459, hZT]
  have hS1 : ∑ Q ∈ S, galois_prime_weight L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (h_loc_20222 Q).2) (h_lt_421 Q).le) ?_
    linarith only [h_loc_10910, h_loc_24871]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_289
  have h_ne_zero_58 : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have h_le_1155 : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((exists_common_period_mod_ideal α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (block_matrix_complexity_bound : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(noe_100 α).1]) ha0.le)) le_rfl
    rw [h_loc_23712]; exact h_loc_24499 _ (noe_100 α).2.2.1
  have h_lt_1202 : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
  refine (PrimeIndexSet.finite_prime_shift_estimate (Ps := S) (sh := fun Q => galois_prime_weight L σ (Q : ℕ)) (r := r)
    (n := fun α => ((exists_common_period_mod_ideal α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := complex_function_space) (infinite_place_bounds_1 := infinite_place_bounds_1) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := block_matrix_complexity_bound) (extension_set_of_finset := w.extension_set_of_finset)
    (height_one_prime_weight := Real.log (P.N₀ : ℝ)) hc matrix_comparison_of_local_data P.two_le_level P.ell_le_m h_loc_5101 ha0 hβ h_mem_1336 h_le_4108
    (fun α => ⟨(noe_100 α).1, (noe_100 α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (noe_100 α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((h_loc_1265 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((h_loc_1265 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_mem_1607 α Q⟩) h_loc_20222 hη.le h_mem_1331 (by positivity) h_loc_12435 (by positivity) h_le_1494 exists_normalized_moment_derivative h_lt_1202 hlq
    (by positivity) h_loc_15926 P.extension_set_le h_ne_zero_58 h_ne_zero_180 hS0 hS1 h_le_1155 (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact h_loc_10887.trans (hI'.trans (add_le_add (add_le_add le_rfl h_loc_15115) le_rfl))

end com_125.Field.Quantitative_1
