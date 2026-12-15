module
public import P.PairCoordinateInjective_M82874
public import P.JointSiegelModulusBound_M07751
public import P.PrimeIntervalExponentialBound_M70164
public import P.FiniteBallConditionOfLe_M17259
public import P.FiltrationEstimateOfIndep_M23301
public import P.SumIteratesEqIterateSum_M44202
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.FamilyBoundComponent_M28500

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem not_mem_two_centered_intervals {g : FiniteSetWithZeroAndFinset} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : False := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hi hj
  obtain ⟨hi1, norm_inv_two_mul_i_le_one⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i)
    (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (not_mem_two_centered_intervals hβ h hi hj).elim
  · exact h
  · exact (not_mem_two_centered_intervals hβ h hj hi).elim

private theorem mem_grid_union_iff {g : FiniteSetWithZeroAndFinset} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [interval_index_unique_1 hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem finite_profile_ball_bound {g : FiniteSetWithZeroAndFinset} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.is_ball_bound (finite_ball_profile_1 g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold finite_ball_profile_1 com_125.bal_100
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((mem_grid_union_iff hβ hμ).2 h), Set.indicator_of_mem ((mem_grid_union_iff hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((mem_grid_union_iff hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((mem_grid_union_iff hβ hμ').1 h'))]
    · rfl
  · unfold finite_ball_profile_1 com_125.bal_100
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem finite_profile_support {g : FiniteSetWithZeroAndFinset} {m l L : ℕ} :
    ∀ j μ, finite_ball_profile_1 g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i := by
  intro j μ h
  unfold finite_ball_profile_1 com_125.bal_100 at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem measurable_set_union_log_cells (g : FiniteSetWithZeroAndFinset) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc

private theorem admissible_scale_pow {c k j : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hW : AdmissibleScale c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : AdmissibleScale j sc g (sc.T ^ k) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_loc_10516 : sc.T ≤ sc.T ^ k := le_self_pow₀ pol_110 (by omega)
  have ten_101 : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ pol_110 hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_1699 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_le_1699 pol_110) hkj
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hW
  refine ⟨h1.trans h_loc_10516, h2.trans h_loc_10516, ten_101.trans h3, hb.trans h4, hb.trans h5, abv_100, fun P hP => ?_, h_loc_9582⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) ten_101
  gcongr

private theorem joint_character_eq_sum {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : characteristic_locus → Box Q} (hB : siegel_uniformization_1 B') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun α o => B' o α)).1 hB
  have h := iterate_reindex w.A.toNormalizedMeasureAction ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold com_125.exists_iterate_close_to_constant
  refine finset_sum_character_congr_1 fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_scale_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.hol_101 (1 / 4) (fun P =>
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
          (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) ω) ≤ sc.τ) →
          matrix_family_bilinear_form (w.A.map_105 P x) (witt_lift_matrix_condition (w.A.res P) B') ≤
            matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (finite_ball_profile_1 g m l L) (E α)) (witt_lift_matrix_condition (w.A.res P) B') + δ) →
      matrix_family_bilinear_form x (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, h_loc_8795⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hS (c₁ + 1)
  obtain ⟨cF, h_cont_47⟩ := exists_measure_approximation_exponent hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ h_loc_12004 hK parabolic_lie_automorphism_exp_of_nilpotent_ad hm h_loc_21562 h_loc_7919 h_loc_2990 h_loc_23769 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have nor_101 : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, h_mem_1684⟩, hW⟩ := hR'
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P₀ hP₀).2
  have h_loc_13118 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have h_ne_zero_368 : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ pol_110 hc1))
  have h_lt_18 : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have h_le_6149 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by omega))
  have h_loc_487 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      have := sc.linear_count_le_log_cube
      have : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
  have h_le_2088 : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.tau_eq_1
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    h_le_2088.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le)
      (div_le_div_of_nonneg_right hee' adj_101.le) 4)
  have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have h_loc_20888 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg hne_106 h_lt_18.le)
      (div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos hee') 20) sc.bound_trans_eq
  let sc' : RationalUltrascale := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.exists_computable_growth_exponent,
    sc.one_le_parameter, sc.log_bound_eq, sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound, h_lt_18, h_le_6149, sc.tau_pos, hτ', h_loc_20888⟩
  have h_loc_2699 : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ h_le_1699 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h_loc_8098 nor_101
  have h_loc_13532 : nonnegative_function_family_bound sc.n (finite_ball_profile_1 g m l L) := family_bound_component hm (measurable_set_union_log_cells g l L)
  have hon : g.is_ball_bound (finite_ball_profile_1 g m l L) := finite_profile_ball_bound (by linarith) hK
  have h_le_3549 : ∀ j μ, finite_ball_profile_1 g m l L j μ ≤ 1 := fun j μ => balanced_indices_estimate_le_one_1 _ _ _ _
  have blo_104 : ∀ α, Nonempty (w.InvariantPairApproximation sc' (Q α) (finite_ball_profile_1 g m l L)) := fun α => by
    refine h_cont_47 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ pol_110 (by omega)) le_rfl
      (admissible_scale_pow hW (by omega) nor_101) (h_loc_2699.trans hG) ?_ h_mem_1684 _ (Q α) h_loc_13532 hon h_le_3549 ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ pol_110 nor_101
      exact h_loc_487.trans h1
    · exact (mul_le_mul_of_nonneg_left h_loc_2699 h_loc_13118).trans (h_loc_23769 α)
    · rw [← Real.exp_log (h_ne_zero_368 α)]
      exact Real.exp_le_exp.2 (by linarith [h_loc_2990 α])
  let J : ∀ α, w.InvariantPairApproximation sc' (Q α) (finite_ball_profile_1 g m l L) := fun α => (blo_104 α).some
  have hUp : siegel_uniformization_1 fun ω α => (B' ω α, Z ω α) :=
    hU.comp (uniform_fibers_of_equiv (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨h_mem_1629, h_loc_10636⟩ := (joint_iff_marginals_and_independence (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have h_loc_20648 : ∀ α, siegel_uniformization_1 (exi_114 (fun o => B' o α) (fun o => Z o α)) := h_mem_1629
  have h_loc_3686 : ∀ α, siegel_uniformization_1 fun o => B' o α := fun α => (uniform_pair_iff.1 (h_loc_20648 α)).1
  have h_loc_20584 : ∀ α, siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := uniform_pair_iff.1 (h_loc_20648 α)
    exact (Indep.finite_polynomial_system_estimate h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have h_loc_24996 : ∀ α, observable_relation (fun o => combine_residue_families_1 (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [combine_residue_families_1, h1, h2]
  have h_loc_6005 : siegel_uniformization_1 fun ω α => combine_residue_families_1 (B' ω) (Z ω) α := uniform_of_solvable_relation hUp h_loc_24996 h_loc_20584
  have h_loc_20694 : Loc B' := (uniform_pair_iff.1 hU).1.1
  have analytic_polynomial_condition_94 : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := com_125.entropy_le_log_card_of_loc h_loc_20694
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (h_ne_zero_368 α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_2990 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_loc_8098 (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (h_ne_zero_368 α) hD]
      nlinarith [h_loc_23769 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have h_le_2625 : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.joint_siegel_modulus_bound w (sc := sc') (q := Q) (s := fun _ => finite_ball_profile_1 g m l L) J
    (B := fun α ω => combine_residue_families_1 (B' ω) (Z ω) α) h_loc_6005 hq h_le_2625 h_loc_20694 analytic_polynomial_condition_94 x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, matrix_family_bilinear_form ((J α).Y fun o => combine_residue_families_1 (B' o) (Z o) α) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => combine_residue_families_1 (B' o) (Z o) α) = valuation_of_directional_difference (fun o => B' o α) (exists_uniform_adjoint_residual_bound fun o => Z o α) := by
      funext o
      simp [combine_residue_families_1, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [heq]
    have h_loc_2635 : FiniteMeasureScaleBounds cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)), h_mem_1684⟩, AdmissibleScale.finite_ball_condition_of_le hW pol_110 hcf⟩
    refine h_loc_8795 w sc' g h_loc_2635 ((pow_le_pow_right₀ h_loc_8098 hcf).trans hG) q₀ hq₀ h_loc_12004 l L hK parabolic_lie_automorphism_exp_of_nilpotent_ad _ m hm
        (family_bound_component le_rfl (measurable_set_union_log_cells g l L)) h_le_3549 hon finite_profile_support (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (h_loc_20648 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 hcf) (by positivity)) (h_loc_21562 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (Nat.cast_nonneg _))
        (h_loc_7919 α)
    · linarith [h_loc_2990 α]
  have h_le_872 : siegel_uniformization_1 B' := (uniform_pair_iff.1 hU).1
  have h_loc_9239 : matrix_family_bilinear_form (w.invariant_approximation_element J fun α ω => combine_residue_families_1 (B' ω) (Z ω) α) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => combine_residue_families_1 (B' o) (Z o) α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => combine_residue_families_1 (B' o) (Z o) α) := fun α =>
      ⟨(J α).toEquivariantApproximation.mean _ (h_loc_20584 α), ((J α).toEquivariantApproximation.fix _ (h_loc_20584 α)).mono (h_loc_24996 α)⟩
    have hy : ∀ α, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (fun ω => (B' ω α, Z ω α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o α) := fun α =>
      ⟨com_125.projection_action_eq_zero_of_loc _ (h_loc_3686 α).1, (bounded_parameter_set_of_loc (h_loc_3686 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (com_125.filtration_estimate_of_indep h_loc_10636 hx hy).2.2
    show matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y fun o => combine_residue_families_1 (B' o) (Z o) α) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ _
    rw [joint_character_eq_sum (w := w) h_le_872, hreg]
    calc ∑ α, matrix_family_bilinear_form ((J α).Y fun o => combine_residue_families_1 (B' o) (Z o) α) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 adj_101.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_loc_15867 : 1 * matrix_family_bilinear_form (w.invariant_approximation_element J fun α ω => combine_residue_families_1 (B' ω) (Z ω) α) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine h_loc_9239.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have hlo_101 : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add h_loc_15867 (le_refl δ)) hlo_101).trans ?_)
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12
