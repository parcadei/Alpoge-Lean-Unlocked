module

public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.ExistsLogarithmicScaleExponent_M90802
public import P.RowDependenceOrExistsInvertibleMinor_M27736
public import P.InvariantPairEstimate_M07945
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.SquareCornerBoundsTrans_M37519
public import P.SquareCornerBoundsWeightedProduct_M67120
public import P.IndepCoordRestrict_M21759
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UltrascalePowerBoundsMono_M20950
public import P.SmulFinsetSumCharacter_M32095
public import P.FiniteBallConditionOfLe_M17259
public import P.ModularScaleLowerBounds_M52030

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

section Helpers

variable {w : com_125.FlatUltrafilterModel}

private theorem square_corner_bounds_trans_1 {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem square_corner_bounds_mono {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e) (he : e ≤ e') :
    SquareCornerBounds y y' e' := fun X hX => (h X hX).trans he

private theorem square_corner_bounds_symm {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

private theorem centered_log_index_unique {g : FiniteSetWithZeroAndFinset} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') : i = i' := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_loc_21736, h2'⟩ := h'
  by_contra eva_108
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ g.beta_condition.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.inv_sq_pos.le
    exact_mod_cast Nat.succ_le_of_lt hab
  rcases Nat.lt_or_gt_of_ne eva_108 with hlt | hlt
  · linarith [key i i' hlt]
  · linarith [key i' i hlt]

private theorem ball_weight_sequence_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : Full_1.ball_weight_sequence g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    unfold Full_1.ball_weight_sequence
    rw [Finset.sum_eq_single i₀]
    · split_ifs <;> simp [hμ]
    · intro i _ eva_108
      have hn : μ ∉ g.tendsto_centered_value_log i := fun h => eva_108 (centered_log_index_unique h hμ)
      split_ifs <;> simp [hn]
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at h
    unfold Full_1.ball_weight_sequence
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    intro i hi
    have hn := h i (Finset.mem_range.mp hi)
    split_ifs <;> simp [hn]

private theorem ball_weight_sequence_bound_2 (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) :
    nonnegative_function_family_bound n (Full_1.ball_weight_sequence g f) := by
  refine ⟨fun j => ?_, ⟨1, ball_weight_sequence_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Full_1.ball_weight_sequence
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.tendsto_centered_value_log i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold Full_1.ball_weight_sequence
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold Full_1.ball_weight_sequence
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private theorem coe_nonnegative_scale_1 {h : ℝ} (hh : 0 < h) : ((nonnegative_scale_2 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
  unfold nonnegative_scale_2
  rw [Real.coe_toNNReal _ (by positivity)]

private theorem centered_log_subset_icc {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (i₀ linear_approximation_filter i : ℕ)
    (hi : i ∈ approximation_indices η i₀ linear_approximation_filter) :
    i < (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).K ∧
      (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).tendsto_centered_value_log i ⊆ Set.Icc (3 * ((nonnegative_scale_2 h : ℝ≥0) : ℝ)) (4 * ((nonnegative_scale_2 h : ℝ≥0) : ℝ)) := by
  simp only [approximation_indices, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hlt, hb⟩ := hi
  unfold matrix_family_prime_weight_condition.admissible_scale_index at hb
  obtain ⟨hb1, hb2⟩ := hb
  push_cast at hb1 hb2
  refine ⟨hlt, ?_⟩
  intro μ hμ
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hμ
  obtain ⟨h1, h2⟩ := hμ
  have e1 : (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp (i * (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).η) =
      h * Real.exp (((i : ℝ) - i₀) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp (i * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * Real.exp ((i + 1) * (finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).η) =
      h * Real.exp (((i : ℝ) - i₀ + 1) * η) := by
    show h * Real.exp (-(i₀ * η)) * Real.exp ((i + 1) * η) = _
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1] at h1
  rw [e2] at h2
  rw [coe_nonnegative_scale_1 hh]
  have l1 := mul_le_mul_of_nonneg_left hb1 hh.le
  have exists_square_decomposition_of_quartic := mul_le_mul_of_nonneg_left hb2 hh.le
  constructor <;> linarith

private theorem marked_fiber_weight_zero (v : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.marked_geometric_fiber) : Full_1.marked_fiber_weight_1 0 v = 0 := by
  cases v <;> simp [Full_1.marked_fiber_weight_1]

private theorem invariant_pair_transport {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.InvariantPairApproximation sc Q a) : ∃ J' : w.InvariantPairApproximation sc Q b, J'.toEquivariantApproximation.toInv_100 = J.toEquivariantApproximation.toInv_100 := by
  subst hab
  exact ⟨J, rfl⟩

private theorem projective_image_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Γ' : Type} [Fintype Γ'] (θ : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : padic_coefficient_condition f) (F : ∀ α, Inv_100 w (Γ α)) :
    SquareCornerBounds (global_bound_of_projective_image θ (exi_108 f hf (Inv_100.wei_100 F))) (exi_108 f hf (Inv_100.wei_100 fun α => global_bound_of_projective_image θ (F α))) 0 := by
  intro X hX
  have hU := uniformization_comp_1 hf X hX
  have key := projective_image_product_apply θ F (fun o => f (X o)) hU
  show dist ((global_bound_of_projective_image θ (Inv_100.wei_100 F)).Y fun o => f (X o)) ((Inv_100.wei_100 fun α => global_bound_of_projective_image θ (F α)).Y fun o => f (X o)) ≤ 0
  rw [key, dist_self]

private theorem scale_box_uniform_fibers {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (c : ℝ≥0) (F : ∀ α : Φ × Fin (r + 1), Inv_100 w (ZMod (q α))) :
    SquareCornerBounds (exi_108 (complex_period_condition.scale_box_equiv_1 q) (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 q))
        (Inv_100.wei_100 fun φ => Inv_100.smul c (Inv_100.wei_100 fun β : Unit × Fin (r + 1) => F (φ, β.2))))
      (Inv_100.smul c (Inv_100.wei_100 F)) 0 := by
  intro X hX
  have h0 := (SquareCornerBounds.smul c (Full_1.FiniteDecomposition.square_corner_bounds_weighted_product F)) X hX
  rw [mul_zero] at h0
  rw [dist_comm]
  refine le_of_eq_of_le ?_ h0
  congr 1
  exact (prime_power_residue_family_condition.IntegrableFunctions_11.smul_finset_sum_character _ _ c).symm

end Helpers

theorem modular_estimate_of_residue_measure (hH : com_125.galois_field_measure_condition) (hT : residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ A : ℝ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ i₀ : ℕ, ⌈C * Real.log Θ / η⌉₊ ≤ i₀ → (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ J₀ : Fin κ → w.InvariantPairApproximation sc q (Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter)
      fun i => if i ∈ approximation_indices η i₀ linear_approximation_filter then m else 0),
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (2 ^ e) ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
      SquareCornerBounds (global_bound_of_projective_image (5 * m : ℝ≥0) (siegel_family_average (nonnegative_scale_2 h) (κ * ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ : NormalizedWeightCoordinates κ m => q) 0 fun α => J₀ α.1)))
        (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
  obtain ⟨c₀, stable_subspace_of_commuting_span⟩ := Full_1.row_100 hT hH
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨ChainMatrixConditions, cf, hM⟩ := stable_subspace_of_commuting_span ce hce (⌈A⌉₊ + 1)
  refine ⟨ChainMatrixConditions, fun C hC => ?_⟩
  obtain ⟨c', con_105⟩ := matrix_family_prime_weight_condition.exists_logarithmic_scale_exponent c₀ (max C cf)
  refine ⟨max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))), ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS i₀ hi₀ hi₀' e q _ he1 intertwine_transformed_operator hq hlq J₀ J
  have h_loc_15872 : c' ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) := le_max_left _ _
  have h_le_8826 : cf ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 3000 ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_loc_24499 : 729 * (⌈A⌉₊ + 2) ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_theta
  have h_le_3767 : 0 < Θ := by linarith
  have h_loc_6797 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  have h_loc_18456 : ∀ k : ℕ, k ≤ max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) → Θ ^ k ≤ sc.T :=
    fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hS.finite_family_condition_35
  have hx : 1 ≤ x := by
    have h1 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by have := hS.log_bound; omega) hS.exists_normal_closure_valuations.scale_error_le_fourth_pow
    have := Nat.lt_ceil.mp h1
    push_cast at this
    linarith
  obtain ⟨val_151, uniform_intermediate_valuation_condition_1, hnm, hq', h_le_632, h_loc_12198, h_le_2266, hCf⟩ := FiniteWeight_1.modular_scale_lower_bounds hS hc3 e he1
  haveI : Nonempty (Fin κ) := ⟨⟨0, val_151⟩⟩
  have h_loc_1689 : (i₀ : ℝ) * η ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ + 1 := by
    have : (C : ℝ) * Real.log Θ ≤ ((max C cf : ℕ) : ℝ) * Real.log Θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C cf) h_loc_6797
    linarith
  obtain ⟨h_loc_2635, h_loc_16275, h_mem_1191⟩ := con_105 ce B x sc h η Θ hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter
    (CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx h_loc_15872 hS.exists_normal_closure_valuations) hce hS.exists_small_power_specialization hS.hundred_le_theta (h_loc_18456 c' h_loc_15872) hS.log_radius_bound h_loc_1689 hS.steps_eq_ceil_log_two
  have h_le_1699 : 1 ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β := (one_le_pow₀ pol_110).trans h_loc_16275.2.2.1
  have h_loc_8098 : 1 ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_18103 : AdmissibleScale cf sc (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) sc.T := com_125.AdmissibleScale.finite_ball_condition_of_le h_loc_16275 pol_110 (le_max_right _ _)
  have h_le_5457 : ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T) ^ cf ≤ sc.G := (pow_le_pow_right₀ h_loc_8098 (le_max_right C cf)).trans h_mem_1191
  have h_le_4697 : sc.G ^ cf ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq h_le_8826).trans hS.exists_normal_closure_valuations.growth_pow_le_lambda
  have h_ne_zero_1056 : 0 < (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β := (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).beta_condition
  have h_le_8096 : (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hS.hη.le))
    exact (mul_le_mul_of_nonneg_left this hS.hh.le).trans (mul_one h).le
  have h_le_8835 : Real.log ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T) ≤ Θ :=
    (Real.log_le_log (mul_pos h_ne_zero_1056 (by linarith)) (mul_le_mul_of_nonneg_right h_le_8096 (by linarith))).trans hS.linear_relation
  have h_le_8004 : (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).η ≤ 1 / 10 := by
    show η ≤ 1 / 10
    linarith [hS.complex_coordinates]
  have h_loc_7035 : ⌈(ChainMatrixConditions : ℝ) * Real.log Θ / (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    show (ChainMatrixConditions : ℝ) * Real.log Θ / η ≤ C * Real.log Θ / η
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) h_loc_6797) hS.hη.le
  have hK : i₀ + ⌈Real.log 2 / (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).η⌉₊ ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).K := by
    show i₀ + ⌈Real.log 2 / η⌉₊ ≤ i₀ + linear_approximation_filter
    rw [hS.steps_eq_ceil_log_two]
  have h_loc_9776 : ((nonnegative_scale_2 h : ℝ≥0) : ℝ) = 2 / 5 * ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * Real.exp (i₀ * (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).η)) := by
    show _ = 2 / 5 * (h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (i₀ * η))
    rw [coe_nonnegative_scale_1 hS.hh, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_le_732 : ((⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) ≤ sc.G ^ 4 :=
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast val_151)) h_le_2266
  have h_loc_5194 : Real.log q + Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have rat_norm_inv_two_le_one : ((2 ^ e : ℕ) : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q := by
    push_cast
    exact hq
  have h_loc_19592 : (ChainMatrixConditions : ℝ) ^ m * sc.Y ^ sc.n * ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β * sc.T) ^ cf ≤ ((2 ^ e : ℕ) : ℝ) := by
    push_cast
    exact hCf ChainMatrixConditions cf (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter).β hC h_le_8826 h_ne_zero_1056 h_le_8096
  have hJt : ∀ α : NormalizedWeightCoordinates κ m, ∃ invariant_pair_approx : w.InvariantPairApproximation sc (2 ^ e) (Full_1.finite_ball_weight_1 (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) (approximation_indices η i₀ linear_approximation_filter) m α.2),
      invariant_pair_approx.toEquivariantApproximation.toInv_100 = (J α).toEquivariantApproximation.toInv_100 := fun α =>
    invariant_pair_transport (concatenate_eq_finite_ball_profile hS.hh hS.hη hS.complex_coordinates hS.m_pos i₀ linear_approximation_filter hS.steps_eq_ceil_log_two α.2) (J α)
  choose J' hJ' using hJt
  have complex_function_pairing : ∀ φ : Fin κ, SquareCornerBounds (global_bound_of_projective_image (5 * m : ℝ≥0)
      (Full_1.modular_invariant_family m 0 (J₀ φ) (2 ^ e) (nonnegative_scale_2 h) ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊))
      (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun β : Unit × Fin (m + 1) => (J (φ, β.2)).toEquivariantApproximation.toInv_100))
      (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) := by
    intro φ
    have key := hM w sc (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) h_loc_2635 h_loc_18103 h_le_5457 hS.exists_small_power_specialization h_le_4697 hS.exists_normal_closure_valuations.eval_fderiv_eq_sum Θ m hS.m_pos hS.nat_abs_le_level_bound hS.log_eq hS.hundred_le_theta
      (h_loc_18456 cf h_le_8826) hS.log_bound_trans h_le_8835 h_le_8004 (nonnegative_scale_2 h) i₀ h_loc_7035 hK h_loc_9776 (approximation_indices η i₀ linear_approximation_filter) m le_rfl hS.nat_abs_le_level_bound
      (fun i hi => centered_log_subset_icc hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter i hi) ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ (Nat.le_ceil _) h_le_732
      q (2 ^ e) ⟨e, rfl⟩ rat_norm_inv_two_le_one h_loc_5194 h_loc_19592 (J₀ φ) (fun l => J' (φ, l))
    simpa only [hJ'] using key
  have hme_108 := (Full_1.bounded_family_estimate (w := w) (Φ := Fin κ) (m := m) (k := 0) (q := q) (q' := 2 ^ e)
    (a := fun _ => Full_1.ball_weight_sequence (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) fun i => if i ∈ approximation_indices η i₀ linear_approximation_filter then m else 0) hS.exists_small_power_specialization
    (fun _ => ball_weight_sequence_bound_2 (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) fun i => by split_ifs <;> [exact hS.nat_abs_le_level_bound; exact Nat.zero_le _])
    (fun _ => ball_weight_sequence_le_one (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates i₀ linear_approximation_filter) _) J₀ (by push_cast; linarith)
    (by simpa [Fintype.card_prod, Fintype.card_fin] using hnm) (by push_cast; linarith [hq]) h_loc_5194
    (by push_cast; exact hq') (ϖ := nonnegative_scale_2 h) h_le_632 h_loc_12198 (R' := ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊)
    (R₁ := κ * ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊) (Nat.le_ceil _) (by simp)).1
  simp only [marked_fiber_weight_zero] at hme_108
  have h2 := SquareCornerBounds.global_bound_of_projective_image (5 * m : ℝ≥0) hme_108
  have h3 := projective_image_bounds (5 * m : ℝ≥0) (complex_period_condition.scale_box_equiv_1 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)
    (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Fin κ × Fin (m + 1) => 2 ^ e))
    (fun φ => Full_1.modular_invariant_family m 0 (J₀ φ) (2 ^ e) (nonnegative_scale_2 h) ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊)
  have h4 := SquareCornerBounds.exi_108 (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : Fin κ × Fin (m + 1) => 2 ^ e)) (SquareCornerBounds.wei_100 complex_function_pairing)
  have h5 := scale_box_uniform_fibers (q := fun _ : Fin κ × Fin (m + 1) => 2 ^ e) (m : ℝ≥0)
    (fun α => (J α).toEquivariantApproximation.toInv_100)
  refine square_corner_bounds_mono (square_corner_bounds_trans_1 (square_corner_bounds_trans_1 (square_corner_bounds_trans_1 h2 h3) h4) h5) ?_
  show prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 0 + Real.sqrt (∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2) + 0 ≤ _
  have hy0 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_3767 _
  have hz : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_le_3767, Real.rpow_neg_one, div_eq_mul_inv]
  have h_le_6314 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hS.hundred_le_theta
  have h_loc_8439 : 0 ≤ Θ ^ (-A) / Θ := div_nonneg hy0.le h_le_3767.le
  have hx1 : Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    apply Real.rpow_le_rpow_of_exponent_le h_le_5806
    push_cast
    linarith [Nat.le_ceil A]
  have hx0 : 0 ≤ Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ)) := (Real.rpow_pos_of_pos h_le_3767 _).le
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-A) / Θ := by
    rw [← hz]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have ha : (1 / 3 : ℝ) ^ 6 = 1 / 729 := by norm_num
    rw [ha]
    have h_loc_21701 : (729 : ℝ) * (⌈A⌉₊ + 2) ≤ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))) : ℕ) := by
      exact_mod_cast h_loc_24499
    have h_lt_815 : 0 < Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) := pow_pos h_le_3767 _
    calc sc.T ^ (-(1 / 729 : ℝ)) = (sc.T ^ (1 / 729 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
      _ ≤ ((Θ ^ (max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2)))))) ^ (1 / 729 : ℝ))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos h_lt_815 _) (Real.rpow_le_rpow h_lt_815.le hS.finite_family_condition_35 (by norm_num))
      _ = Θ ^ (-(((max c' (max cf (max 3000 (729 * (⌈A⌉₊ + 2))))) : ℕ) * (1 / 729 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le, Real.rpow_neg h_le_3767.le]
      _ ≤ Θ ^ (-(A + 1)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_le_5806
          have := Nat.le_ceil A
          linarith
  have hsum : ∑ _φ : Fin κ, (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 = κ * (Θ ^ (-((⌈A⌉₊ + 1 : ℕ) : ℝ))) ^ 2 := by
    simp
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod]
  have hs1 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.mpr (by exact_mod_cast val_151)
  have hss : Real.sqrt κ ≤ Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]
  have p1 := mul_le_mul_of_nonneg_left hx1 (Real.sqrt_nonneg (κ : ℝ))
  have p2 : Θ ^ (-A) / Θ ≤ Real.sqrt κ * (Θ ^ (-A) / Θ) := le_mul_of_one_le_left h_loc_8439 hs1
  have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left h_le_6314 (Real.sqrt_nonneg (κ : ℝ))
  have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_left hss hy0.le
  have closed_pair_orbit_bound : 0 ≤ Real.sqrt κ * Θ ^ (-A) := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have mul_vec_mem : Real.sqrt κ * (Θ ^ (-A) / 100) = Real.sqrt κ * Θ ^ (-A) / 100 := by ring
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2
