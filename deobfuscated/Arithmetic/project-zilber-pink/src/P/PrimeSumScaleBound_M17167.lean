module
public import P.LengthLeLog_M41901
public import P.GaloisScaleParameterTransfer_M70148
public import P.FamilyBoundComponent_M59124
public import P.PeriodWindowBound_M72782
public import P.ExistsIntegerFiltration_M24572
public import P.AuxiliaryScaleEstimate_M56604

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 FinitePrimeSets

set_option maxHeartbeats 800000 in
theorem prime_sum_scale_bound (hW : Nonempty FlatUltrafilterModel) (hH : galois_field_measure_condition) (h_le_1259 : galois_number_field_condition_7) (hC : galois_measure_condition_2)
    (hR : galois_number_field_condition_4) :
    ∃ c c' block_matrix_complexity_bound cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : PairedUltrascaleData c c' block_matrix_complexity_bound cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (prime_scale_1 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            prime_scale_1 (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, nonvanishing_on_closed_ball_of_frequently⟩ := h_le_1259
  obtain ⟨block_matrix_complexity_bound, hineq⟩ := galois_scale_parameter_transfer hH hC hR
  obtain ⟨cH, h_cont_47⟩ := exists_constant_of_galois_measure hH
  refine ⟨c, c', block_matrix_complexity_bound, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, exists_common_period_mod_ideal, iA, is_term_binary_apply, F, infinite_place_bounds_1, matrix_comparison_of_local_data, hkle, h_loc_5101, h_le_8458, noe_100, h_analytic_40, h1, h0, h_loc_1265, h_monic_9, h_ne_zero_193, hFa, h_mono_14,
    h_loc_6618, hsum, hn, h_loc_21325⟩ := nonvanishing_on_closed_ball_of_frequently w m P.ℓ P.sc P.sc₁ P.g P.L P.exponent_le P.two_le_level P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.scale_bounds_1 P.scale_bounds P.parameter_eq P.ell_le_m P.length_pow_le P.scale_eq_4 P.logarithmic_bound_2 P.exp_growth_le P.pow_le_scale
  clear nonvanishing_on_closed_ball_of_frequently
  have par_101 : (2 : ℝ) ≤ m := P.two_le_level.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [par_101]
  have hβ := P.g.beta_condition
  have hη := P.g.inv_sq_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have parabolic_automorphism_and_mul_inv : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have rat_norm_inv_two_le_one : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have h_le_2393 : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ tangent_size_one_of_height_axioms h
  have h_ne_zero_1187 : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.mul_log_prime_le_time
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_arg_7427
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with h_loc_306
  have h_le_8677 : 2 ≤ vr := P.two_le_exp_mul_eta
  set j₀ := β * vr with degree_budget
  set wd := j₀ * (m : ℝ) ^ c with h_loc_18223
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have h_loc_20383 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨inv_height_bound_iff_mul_mem, hgq⟩ : ∃ inv_height_bound_iff_mul_mem : ℕ → ℕ, ∀ n, inv_height_bound_iff_mul_mem n + 1 = (P.q₀ : ℕ) ^ (n + P.level_1 + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.level_1 + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have h_loc_18040 : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have h_loc_10916 : AdmissibleScale cH P.sc₁ P.g P.T' := by
    have h := P.admissible_aux_scale; unfold AdmissibleScale at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hme_112 : ∀ α, Nonempty (w.InvariantPairApproximation P.sc₁ (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) (P.g.ball_pair_weight (iA α) (is_term_binary_apply α))) := by
    intro α
    have hb := noe_100 α
    rw [← P.g.concatenate_eq_ball_pair_weight hb.2.2.2.2.2]
    refine h_cont_47 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.scale_le_aux) (by rw [P.e₁]; exact P.inv_aux_le_error) h_loc_10916
      (by rw [P.G₁]; exact P.beta_mul_aux_pow_le) (by rw [P.τ₁]; exact P.tau_le_inv_pow) (by rw [P.τ₁]; exact P.inv_beta_le_tau) _ _
      (ValuativeRankOneBounds.concatenate_intervals_bound_1 _ (fun i => ?_)) (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) ?_ ?_
    · rw [P.n₁]; unfold FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.modified_scale_le_pow.trans (h_le_2393 _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (h_le_2393 _ _ (by have := P.scale_pow_le_current_index_1; omega)).trans h_ne_zero_1187
  have hJB : ∀ α, Nonempty (w.InvariantPairApproximation P.sc ((P.q₀ : ℕ) ^ P.k) ((exists_common_period_mod_ideal α).measure_profile (iA α))) := by
    intro α
    have hb := noe_100 α
    rw [← (exists_common_period_mod_ideal α).concatenate_eq_measure_profile (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_cont_47 w P.sc P.g P.T' P.scale_le_aux P.inv_aux_le_error P.admissible_aux_scale P.beta_mul_aux_pow_le P.tau_le_inv_pow P.inv_beta_le_tau _ _
      (ValuativeRankOneBounds.concatenate_intervals_bound_1 _ (fun i => ?_)) (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) ?_ ?_
    · rw [P.n_eq]; unfold Tow_100.rank_one_bounds_1 Tow_100.linear_functional_bound_of_thresholds; dsimp only
      have := (exists_common_period_mod_ideal α).anti (Nat.zero_le i); have := hb.2.2.1; unfold Tow_100.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.modified_scale_product_le_pow
    · push_cast; exact h_ne_zero_1187
  have unit_scale_pair_approx := fun α => (hme_112 α).some
  have JB := fun α => (hJB α).some
  have h_loc_23712 : ∀ α, (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((exists_common_period_mod_ideal α).n + P.level_1 + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨h_loc_6093, h_loc_24806⟩ := h_loc_21325 ((P.q₀ : ℕ) ^ P.k) inv_height_bound_iff_mul_mem (by push_cast; exact P.scale_product_le_pow)
    (by push_cast; rw [Real.log_pow]; exact P.mul_log_base_le)
    (fun α => by
      have hb := noe_100 α
      obtain ⟨hA1, hA2⟩ := P.indexed_scale_bounds (exists_common_period_mod_ideal α).n hb.2.2.1
      refine ⟨by rw [h_loc_23712]; exact hA1, ?_, by rw [h_loc_23712]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.scale_pow_le_current_index_1; omega)) unit_scale_pair_approx JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_growth_le
  have htA : ∀ α, is_term_binary_apply α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (is_term_binary_apply α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_40 α
    linarith only [h2, h3, h4, htop, ha0]
  have h_le_6760 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_loc_306, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.filtration_mono
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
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
  have adj_101 : 100 ≤ T := P.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_le_8677, par_101]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.generated_space_le_of_mem
  have h_lt_421 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_mem_769 : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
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
  have h_lt_1202 : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
  have hlg : ∀ α, Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) =
      (((exists_common_period_mod_ideal α).n + P.level_1 + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, h_loc_23712]
  have h_le_7556 : ∀ α, Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ h_lt_1202
    exact_mod_cast (by have := (noe_100 α).2.2.1; have := P.scale_pow_le_current_index_1; omega)
  have h_loc_8549 : ∀ α, 0 ≤ Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have h_loc_24232 : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le) (h_le_7556 α) (h_loc_8549 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_23757 : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.exceptional_generator_bound
  have h_ne_zero_134 : 0 < ℓ := by linarith [P.two_le_level]
  have first_period_eq : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have h_le_4943 : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle h_le_4943
    linarith only [e1, e2, h_loc_24232, h_loc_23757, hX1]
  have h_loc_16078 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have spe_100 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, spe_100, h_loc_23757]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.block_scale_bounds P.q₀ P.modulus_le_two_mul_pow (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.pow_le_scale) P.L exists_common_period_mod_ideal iA is_term_binary_apply P.filtration_mono P.exp_eta_le_discounted_base
    (fun α => (noe_100 α).2.2.2) h1 h0 (fun α => (noe_100 α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (exists_common_period_mod_ideal α).n + P.level_1) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (noe_100 α).2.2.1; have := P.scale_pow_le_current_index_1; omega) P.twenty_le_exponent
    (fun α => P.scaled_size_le_pow.trans (h_le_2393 _ _ (Nat.le_add_left _ _))) le_rfl P.mul_log_prime_le_time
    (fun α => inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.moment_le_pow)
    unit_scale_pair_approx JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ h_loc_6093 h_loc_24806 (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.le_three_mul_of_two_le_genus) hDA h_loc_16078 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [par_101])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (h_mem_769 Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 h_mem_1607
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (h_lt_421 Q).le)
  have h_loc_8506 : 0 ≤ infinite_place_bounds_1 := le_trans (by positivity) h_loc_5101
  have h_loc_506 : infinite_place_bounds_1 * j₀ / wd ≤ 1 := by
    rw [div_le_one h_loc_20383, h_loc_18223]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [par_101]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have spe_100 := mul_le_mul_of_nonneg_right (h_le_8458.trans e1) e2.le
    linarith only [spe_100]
  have hS := period_window_bound exists_common_period_mod_ideal iA is_term_binary_apply P.filtration_mono (fun α => (noe_100 α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinite_place_bounds_1 := infinite_place_bounds_1) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_40 h_loc_20383 hm0 rfl h_loc_8506 h_loc_506 (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have h_le_4308 := (h_mem_769 Q hQ).1
      have commute_adjoin_of_commute_pow : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (noe_100 α).2.1 ha0.le; linarith only [e1]) (by positivity) h_le_4308
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (h_loc_1265 α).1)
    (div_nonneg hβ.le (by linarith only [adj_101])) s
    (fun α Q _ => by
      rw [h_arg_579]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have h_loc_18102 : ∀ α, r α * a = P.g.β * Real.exp ((is_term_binary_apply α : ℝ) * P.g.η) := h_analytic_40
  simp only [← h_loc_18102] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [h_le_8677, par_101]
  have h_loc_8470 : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, par_101]
  have h_le_4108 : (m : ℝ) ≤ T := hvm.trans (h_loc_8470.trans hZT)
  have h_le_6325 : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [h_le_8677]) (by nlinarith only [par_101])
    linarith only [this, h_loc_8470, hZT]
  have h_loc_3903 : Real.log T ≤ ℓ := P.log_scale_le_2
  have h_loc_5586 : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) h_le_6325).trans h_loc_3903
  have h_loc_24871 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans h_loc_3903
  obtain ⟨hS0, hS1⟩ := sum_log_div_prime_le_1 ⌈8 * (c : ℝ) * m⌉₊ map_zeta_ratio
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.log_modulus_le_2
  have h_loc_1207 : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) par_101
  have hDA := log_weight_bound (r := r) (nn := fun α => ((exists_common_period_mod_ideal α).n : ℝ)) (a := a) (infinite_place_bounds_1 := infinite_place_bounds_1) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (h_arg_9996 := P.L * P.g.η) (m := m) (nb := ((P.level_1 + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(noe_100 α).1], (noe_100 α).2.1⟩) P.two_le_level h_lt_1202 hlq
    (by linarith only [hlq, h_loc_5586, h_loc_1207, P.two_le_level]) P.exponent_mul_log_le hn h_loc_8506
  have h_loc_21218 : ∑ α, r α * a * Real.log (↑(inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * infinite_place_bounds_1 * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have h_mem_1331 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.eta_le_inv hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_loc_12435 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.filtration_mono
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_loc_5586]
  have h_le_1907 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [h_le_8677])
      nlinarith only [this, par_101]
    have := (Real.log_le_log (by positivity) h).trans h_loc_24871
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_le_1907, P.two_le_level]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have h_loc_16951 : β ≤ j₀ := by rw [degree_budget]; nlinarith only [h_le_8677, hβ]
  exact auxiliary_scale_estimate hc matrix_comparison_of_local_data P.two_le_level P.ell_le_m h_loc_5101 ha0 hβ (by linarith only [h_loc_16951, h_le_6135, hβ]) h_le_4108
    (fun α => ⟨(noe_100 α).1, (noe_100 α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (noe_100 α).2.2.1⟩)
    (fun α => ⟨by positivity, ((h_loc_1265 α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, h_mem_1607 α Q⟩) hη.le h_mem_1331 (by positivity) h_loc_12435 P.mul_log_base_le
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [h_loc_24871])) h_loc_21218
    (le_of_eq (by rw [← hmM]; ring)) key
    (prime_scale_sum_le (by positivity) (by linarith only [par_101]) (by positivity)) hY

end com_125
