module
public import P.BilinearOperationBound_M26065
public import P.LatticePointHeightEstimate_M82320
public import P.ProjectiveValueComparison_M47090
public import P.ThetaSignedValueReindex_M95471
public import P.PairingResidueWeights_M05742
public import P.FiniteIndexBoundsMono_M22007
public import P.BallScaleIndependenceEq_M73284

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.PrimeDistribution_2

theorem exists_residue_rank_split_bound : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.InvariantPairApproximation sc Q (finite_ball_profile_2 g f r k α)) (CommutingMultiplicative : ∀ α, w.InvariantPairApproximation sc Q (indexed_ball_profile g f r m α)),
      siegel_scale_estimate sc (sc.τ / sc.T) (invariant_approximation_family r k m J₁ CommutingMultiplicative q' ϖ R)
        (fun P E => ultrafilter_prime_weight sc.n ϖ m k g f P (residue_vector_transform k m E)) (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_loc_2028 h_mem_1191 aev_102 h_le_4697 Θ r m k hr uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀ hϖ f pairing_neg_left hft R hR1 h_le_389
    Q q' _ _ hQ h_loc_2990 hq' J₁ CommutingMultiplicative
  let J : ∀ i α, w.InvariantPairApproximation sc Q (finite_ball_weights_1 g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.InvariantPairApproximation sc Q (finite_ball_weights_1 g f r m k i α)) CommutingMultiplicative (fun _ => J₁)
  have h_loc_11649 : invariant_approximation_family r k m J₁ CommutingMultiplicative q' ϖ R = Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R fun i =>
      Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') (marked_fiber_triple i) 0
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 (J i)))) := by
    unfold invariant_approximation_family siegel_family_average
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h_loc_11649]
  classical
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_mem_1543 : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := scaled_parameter_le_small_power hΘ theta_pow_le_scale_1
    norm_num
    linarith
  have log_height_le_of_size_bound : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := scaled_parameter_le_small_power hΘ theta_pow_le_scale_1
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := h_loc_2028.2
    have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ pol_110 (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
    have h_ne_zero_1056 : 0 < g.β := g.beta_condition
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_1056.le he
    have h_loc_18083 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_thirtieth_power]
    rw [hϖ]
    linarith [sc.hundred_le_thirtieth_power]
  have h_le_4013 : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, parabolic_lie_automorphism_exp_of_nilpotent_ad, hβ, -⟩ := h_loc_2028.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.inv_sq_pos.le)).trans parabolic_lie_automorphism_exp_of_nilpotent_ad
    have h_ne_zero_1056 : 0 < g.β := g.beta_condition
    have h_loc_8098 : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ pol_110
      nlinarith
    have ten_101 : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_loc_8098 (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have continuous_matrix_eq : 1 ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
    exact (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans h_le_4697
  have hnd : ∀ i (u : ℤ), marked_fiber_triple i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [marked_fiber_triple] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := scaled_parameter_le_small_power hΘ theta_pow_le_scale_1
    intro i
    have h_loc_8932 : ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [bounded_weighted_family_estimate, marked_fiber_triple] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, nonnegative_function_family_bound sc.n (finite_ball_weights_1 g f r m k i α) := by
    intro i α
    rcases ball_term_zero_or_weight g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact ball_weight_sequence_bound g f pairing_neg_left
  have hg : ∀ i α j μ, finite_ball_weights_1 g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases ball_term_zero_or_weight g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [ball_scale_independence_eq]
      unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := scaled_parameter_le_small_power hΘ theta_pow_le_scale_1
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have exh_100 : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have h_loc_21546 : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') (marked_fiber_triple i)
      ((0 : Fin 3 → ℝ≥0) i) (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro i
    have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith [sc.hundred_le_thirtieth_power]
    refine ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate aev_102 (marked_fiber_triple i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => h_loc_2990) hnm) ?_
    rw [le_div_iff₀ h_ne_zero_1094]
    linarith [hR1]
  have S0 := complex_period_condition.lattice_point_height_estimate (Φ := Unit) aev_102 zero_one_two_injective (by norm_num) h_mem_1543 exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound ϖ htT h_le_4013 R h_le_389 hΛ marked_fiber_triple
    hnd (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) 0 hc hst hg hnm exh_100 J h_loc_21546 hQ' ho
  have h_loc_19816 : 1 < 3 * (ϖ : ℝ) := by linarith [sc.hundred_le_thirtieth_power]
  have h_lt_816 : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, parabolic_lie_automorphism_exp_of_nilpotent_ad, hβ, hlo, -, h_arg_4332, h_loc_5707, -⟩ := h_loc_2028.2
    intro P hP
    have h_lt_244 : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (h_loc_5707 P hP).1
      rw [h_arg_4332]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.inv_sq_pos.le)).trans parabolic_lie_automorphism_exp_of_nilpotent_ad
    have h_ne_zero_1056 : 0 < g.β := g.beta_condition
    have combined_bound_eq : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ pol_110 (by norm_num)
    have h_le_1196 : 100 ≤ g.β := by linarith [sc.hundred_le_thirtieth_power]
    have h_mem_2083 : 100 * 100 ≤ g.β * sc.T := mul_le_mul h_le_1196 sc.hundred_le_thirtieth_power (by norm_num) h_ne_zero_1056.le
    have h_loc_22088 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have h_le_7863 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
    have h_le_1600 : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ h_le_5806 (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he h_ne_zero_1056.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have h_loc_13532 : ∀ j μ, ball_weight_sequence g f j μ = IsSaturated_1.algebraic_independent_of_adjoin_eq_top (ball_scale_bound_1 g f) j μ := ball_scale_independence_eq g f
  have h_loc_19966 : ∀ P ∈ sc.ω.S, IsSaturated_1.SupportedCountingFunction (P : ℕ) sc.n ϖ (ball_scale_bound_1 g f) := by
    intro P hP
    have h_loc_18809 : Ari_102.Pri_101.ima_100 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.exists_int_of_linear_tests.1 P
    refine ⟨?_, ball_scale_le_uniform g f pairing_neg_left, fun μ hμ => ?_, ?_⟩
    · classical
      unfold ball_scale_bound_1
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.tendsto_centered_value_log i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [ball_scale_on_cell g f hi₀ hμ']
        by_contra eva_108
        exact hμ ((hft i₀ eva_108).2 hμ')
      · simp only [not_exists, not_and] at h
        exact ball_scale_eq_zero_off_grid g f h
    · rw [h_loc_18809]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (h_lt_816 P hP).2]⟩
  have hlo_102 : ∀ P ∈ sc.ω.S, ∀ E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      ultrafilter_prime_weight sc.n ϖ m k g f P (residue_vector_transform k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (complex_period_condition.extended_residue_parameter (w := w) P sc.n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) 0 (finite_ball_weights_1 g f r m k) E)
          (complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0))) :=
    fun P hP E hE => supported_ball_coordinate_bound uniform_intermediate_valuation_condition_1 sc.one_le_parameter (by
      intro h0; rw [h0] at h_loc_19816; norm_num at h_loc_19816) P (sc.ω.seven_le_mem P hP) (h_lt_816 P hP).1 (h_loc_19966 P hP) h_loc_13532 hst E hE
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧
      3 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    have h3 := scaled_parameter_le_small_power hΘ theta_pow_le_scale_1
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := fifth_error_le_half_sixth sc h2
    have abv_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold indexed_polynomial_family_parameter_condition.hol_101 at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hlo_101.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun valuation_transfer_of_weights => hP.2 ?_⟩
    intro E hE h_loc_11213
    have h1 := valuation_transfer_of_weights E hE h_loc_11213
    rw [hlo_102 P hP.1 E hE]
    show dist (w.A.map_105 P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, (w.core P).map_nnreal_smul, MetricCone.dist_smul_smul]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 := hlo_101.2
  · intro P _ _
    exact sc.ω.nonneg P

end ExtendedRiemannHypothesis_1.Full_1
