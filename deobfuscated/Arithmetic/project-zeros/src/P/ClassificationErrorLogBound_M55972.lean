module

public import P.NegMulErrorBound_M48366
public import P.FiniteRangeComparison_M77547
public import P.ModularEstimateOfDomination_M58996
public import P.UniformizationRowSum_M01645
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.LocalPrimeWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem classification_error_log_bound {Γ Δ : Type} [Fintype Γ] {D : characteristic_locus → Γ} {β : characteristic_locus → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (thi_100 fun o => D o ≠ f (β o)) +
      (thi_100 fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := entropy_le_prediction_error hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (exi_114 D β) := entropy_le_of_observable (hD.exi_114 hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem dist_cone_le_four (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) {E E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') :
    dist (w.con_100 P n a E) (w.con_100 P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [(w.core P).coordinate_map_isometry.dist_eq]
    have hm := com_125.Cone.filtration_increment_dist_le (w.sys P h7) ha (ϱ := 1) (fun μ _ => harnack_imaginary_part 0 μ) hE hle_121
    simpa using hm
  · rw [dist_self]; positivity

theorem bounded_prime_family_comparison {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, nonnegative_function_family_bound n (a α)) (harnack_imaginary_part : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) (hle_121 : siegel_uniformization_1 fun o α => E' α o) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (E α))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have h_loc_6740 : ∀ F : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a α) (F α)) =
      (w.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
    simp only [FlatUltrafilterModel.con_100, dif_pos hP]
    exact (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).symm
  rw [h_loc_6740 E, h_loc_6740 E', (w.core P).coordinate_map_isometry.dist_eq]
  have hm := com_125.Cone.dist_homogeneous_span_le_entropy (w.sys P hP) ha (ϱ := 1) (fun α μ _ => harnack_imaginary_part α 0 μ) hE hle_121
  simpa using hm

theorem local_disagreement_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : characteristic_locus → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : thi_100 (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * int_to_lex_product τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.exi_114 hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_loc_7549 : (thi_100 fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = thi_100 fun o => X o ≠ X' o :=
    FiniteMeasureModels.frame_matrix_congr fun o => by split_ifs with h <;> simp [h]
  have h_ne_zero_368 : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have h_loc_7619 : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have h_le_7367 : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [h_loc_7619, Real.log_prod fun α _ => h_ne_zero_368 α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_le_7719 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at h_le_7367 hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', h_le_7367] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := entropy_le_bin_entropy_add_mul_log hβ none
  rw [h_loc_7549] at hF
  have hp0 := FiniteMeasureModels.frame_weight_nonneg fun o => X o ≠ X' o
  have hb := bin_entropy_le_three_mul_rpow hp0 (FiniteMeasureModels.event_weight_le_one _)
  have hr : (thi_100 fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have h_lt_325 : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (thi_100 fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr h_le_7719 h_lt_325 h_le_4907
      _ = τ + 2 * (τ * S) := by ring
  have h_loc_20735 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases h_le_4907.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have valuation_condition_of_analytic_hypotheses : int_to_lex_product τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold int_to_lex_product; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * int_to_lex_product τ S) ^ 2 = 4 * int_to_lex_product τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * int_to_lex_product τ S) ^ 2 := by
    have neg_three_quarters_lt_im : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg h_le_4907 _
    have h_mem_1138 : 0 ≤ τ * S := mul_nonneg h_le_4907 hS0
    rw [h4, valuation_condition_of_analytic_hypotheses]; linarith
  calc _ ≤ √((2 * int_to_lex_product τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * int_to_lex_product τ S := Real.sqrt_sq (by unfold int_to_lex_product; positivity)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.LocalPrimeWeights
