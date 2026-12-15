module
public import P.InvariantPairEstimate_M07945
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.ScaleErrorLeNegMulBound_M41967
public import P.ClassificationErrorLogBound_M55972
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.NonnegativeFamilyBoundZero_M16394
public import P.EquivariantFamilyEstimate_M50305
public import P.BaseChangeWeightBound_M95397
public import P.ModularEstimateOfDomination_M58996

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.ResidueWeights
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.LocalPrimeWeights in
set_option maxHeartbeats 800000 in
private theorem log_moduli_scale_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (h_arg_2285 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α))
    (c : σ → ℝ≥0) (h_loc_8932 : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    dist_le_of_observable_family_close (Inv_100.wei_100 fun α => Inv_100.smul (c α) (J α).toEquivariantApproximation.toInv_100) S 8 (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ S := Real.sqrt_nonneg _
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_loc_20242 : 0 ≤ neg_mul_error_bound sc 1 := Real.rpow_nonneg h_loc_18580.le _
  show dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ neg_mul_error_bound sc 1 * √(Fintype.card σ) + 8 * int_to_lex_product τ S
  rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_5199
  · have h_loc_24996 : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [h_loc_24996, dist_self]; positivity
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← h_loc_22791] at hσ ⊢
  have h_le_1119 : 0 < N := h_loc_22791 ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.ultrascale_error_le
  have hG : 100 ≤ sc.G := h_loc_22210.trans sc.cubic_splitting_bound
  have hlo_156 := NonnegativeLogarithms.ten_mul_rpow_le_scale hT
  have h_le_8587 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
  have h_loc_17465 : (N : ℝ) ≤ sc.T := by linarith
  have h_loc_18399 : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have h_loc_13876 := sc.tau_pos
  have h_loc_6168 := NonnegativeLogarithms.tau_mul_cube_le_fourth_pow (sc := sc)
  have combined_bound_eq : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_24018 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left combined_bound_eq h_loc_13876.le) h_loc_6168
  have h_lt_1240 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have h_mem_2368 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) h_loc_13876.le
    linarith
  have h_loc_451 := NonnegativeLogarithms.scale_error_le_neg_mul_bound hT
  have h_le_335 : neg_mul_error_bound sc 1 ≤ 1 := by
    unfold neg_mul_error_bound; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_loc_606 : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_17465 he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => siegel_uniformization_coordinate_3 (X := fun α o => X o α) hX α
  have h_loc_6182 : ∀ α, siegel_uniformization_1 fun o => X' o α := fun α => siegel_uniformization_coordinate_3 (X := fun α o => X' o α) hX' α
  have hΛ := logarithmic_growth_estimate_1 hG he0 he1 hN1 h_loc_18399 sc.bound_trans_eq
  obtain ⟨hA, hC⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (h_loc_22791 ▸ le_rfl) h_le_1119
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_loc_2770 α))
    (fun α _ => (J α).approx _ (h_loc_2770 α)) (fun α _ => h_loc_8932 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (h_loc_22791 ▸ le_rfl) h_le_1119
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_loc_6182 α))
    (fun α _ => (J α).approx _ (h_loc_6182 α)) (fun α _ => h_loc_8932 α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_loc_2770 α)
  have hM' := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (h_loc_6182 α)
  obtain ⟨β, h_arg_7427⟩ : ∃ β : characteristic_locus → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [h_arg_7427]
    exact (hX.1.exi_114 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_le_3169 : √(H β) ≤ 2 * int_to_lex_product τ S := by
    rw [h_arg_7427]; exact local_disagreement_estimate hX.1 hX'.1 h_le_4907 hτ1 hpr hS
  have h_loc_21951 : sc.ω.hol_101 (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * int_to_lex_product τ S + 2 * sc.e) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM hC)
      (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have tan_101 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_mem_1963 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [h_mem_1963 α, tan_101 α]
      exact_mod_cast h'
    have h_ne_zero_910 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (tan_101 α)]; push_cast; nlinarith [h_mem_1963 α]
    obtain ⟨E, h_loc_22855, h_arg_6789⟩ := uniform_coordinates_at_good_prime (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', h_loc_19829, h_loc_20721⟩ := uniform_coordinates_at_good_prime (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have h_mem_1119 : ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (h_arg_6789 α).trans (h_ne_zero_910 α)
    have h_loc_22910 : ∀ α, thi_100 (fun o => E' α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (h_loc_20721 α).trans (h_ne_zero_910 α)
    have h3 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y fun o => X o α))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.map_105 P ((J α).Y fun o => X o α)) (c α • w.con_100 P sc.n (a α) (E α)) :=
            dist_finset_sum_le_sum_dist_1 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [MetricCone.dist_smul_smul]
            exact (mul_le_of_le_one_left dist_nonneg (h_loc_8932 α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨siegel_uniformization_coordinate_3 h_loc_22855 α, (h_mem_1119 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_22791]
    have h_loc_24669 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y fun o => X' o α))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.map_105 P ((J α).Y fun o => X' o α)) (c α • w.con_100 P sc.n (a α) (E' α)) :=
            dist_finset_sum_le_sum_dist_1 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [MetricCone.dist_smul_smul]
            exact (mul_le_of_le_one_left dist_nonneg (h_loc_8932 α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨siegel_uniformization_coordinate_3 h_loc_19829 α, (h_loc_22910 α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_22791]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_loc_19329 : ∀ o, (∀ α, E α o = derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X o α) o) →
        (∀ α, E' α o = derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, h_arg_7427, hf]
      split_ifs with h
      · simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]
      · simp [derivation_residue_set, exists_uniform_adjoint_residual_bound]
    have hπ : thi_100 (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ thi_100 fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X o α) o ∨ E' α o ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X' o α) o :=
            ResidueSums.event_functional_mono fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (h_loc_19329 o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), thi_100 fun o =>
              E α o ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X o α) o ∨ E' α o ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound fun o => X' o α) o :=
            com_125.measure_finset_union_le_sum _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (ResidueSums.measure_le_add_of_cover fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (h_mem_1119 α) (h_loc_22910 α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_22791]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (h_loc_22855.1.exi_114 h_loc_19829.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have h_loc_576 := classification_error_log_bound hD hβ f
    have uniformizer_ne_zero_1 := FiniteMeasureModels.frame_weight_nonneg fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_6114 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.exists_computable_growth_exponent P hP).2) (Nat.cast_nonneg _)).trans sc.log_bound_eq
    have hle_124 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, h_loc_22791]
    have h_loc_15252 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_loc_17465 h_loc_13876.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have h_mem_518 : (thi_100 fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left h_le_6114 (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul h_loc_17465 h_loc_17465 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have h_loc_18716 := NonnegativeLogarithms.bin_entropy_add_le_sq (sc := sc) uniformizer_ne_zero_1 (hπ.trans h_loc_15252) h_mem_518
    have h_ne_zero_173 : 0 ≤ H β := entropy_nonneg β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * int_to_lex_product τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h_ne_zero_173, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * int_to_lex_product τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), (siegel_uniformization_1 fun o α => F α o) →
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (F α)) =
          prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.cone_smul_coeff P (J α).concatenate_intervals (c α) (siegel_uniformization_coordinate_3 (X := F) hF α)).symm
    have orbit_height := bounded_prime_family_comparison (w := w) P h_le_1176 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).concatenate_intervals.smul (c α)) (fun α m μ => mul_le_one' (h_loc_8932 α) ((J α).le_one m μ)) h_loc_22855 h_loc_19829
    rw [← hcone E h_loc_22855, ← hcone E' h_loc_19829] at orbit_height
    rw [dist_comm] at h_loc_24669 hc'
    have t1 := dist_triangle4 (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y fun o => X o α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (E α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.con_100 P sc.n (a α) (E' α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • w.A.map_105 P ((J α).Y fun o => X' o α))
      (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_22791]
  have h_loc_19980 := NonnegativeLogarithms.squared_log_error_le_lambda hG he0 he1 hN1 h_loc_18399 sc.bound_trans_eq
  have h_loc_19293 := combined_log_error_le hG he0 he1 hN1 h_loc_18399 sc.bound_trans_eq h_loc_19980
  have root_relations : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.weighted_fiber_comparison hA hA' (by positivity : (0 : ℝ) < sc.e / 64) root_relations root_relations hK sc.ω h_loc_21951
    (by rw [hsum]; linarith)
  have h_loc_12107 : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_loc_12107] at key
  have h_le_7382 : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have h_le_857 : neg_mul_error_bound sc 1 ≤ neg_mul_error_bound sc 1 * √(N : ℝ) := le_mul_of_one_le_right h_loc_20242 h_le_7382
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem indexed_residue_family_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    dist_le_of_observable_family_close (complex_period_condition.invariant_family_of_approximations ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have h_le_5179 : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (h_le_5179 α) bot_le
  have h_le_8713 : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := h_le_5179 α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := FiniteIndexData.analytic_matrix_bounds_smul_1 K (log_moduli_scale_estimate hT hσ h_loc_21966 J c hc1 hS)
  have hY : ∀ Z, (complex_period_condition.invariant_family_of_approximations ρ₀ J).Y Z =
      ((Inv_100.wei_100 fun α => Inv_100.smul (c α) (J α).toEquivariantApproximation.toInv_100).smul K).Y Z := by
    intro Z
    show (prime_power_fiber_scaling_finset_sum Finset.univ fun α => _) = K • prime_power_fiber_scaling_finset_sum Finset.univ fun α => c α • _
    rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 1; funext α
    rw [smul_smul, h_le_8713]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end ExtendedRiemannHypothesis_1.Full_1.ResidueWeights
