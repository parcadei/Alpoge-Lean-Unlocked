module

public import P.CardCarryPairsLe_M70258
public import P.IndependentPairApproximation_M17583
public import P.FiltrationEstimateOfIndep_M23301
public import P.SumCharacterEqJointCondition_M70864
public import P.SiegelUniformizationUnitShear_M44414
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem zero_add_left {A : DenseRationalPlaceSystem} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := smul_add_smul_same (0 : ℝ≥0) 1 x
  rwa [MetricCone.zero_smul', one_smul, zero_add, one_smul] at h

theorem dist_sum_le_sum_dist_1 {A : DenseRationalPlaceSystem} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

def exists_polynomial_specialization (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def box_coordinate_bit {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.box_place_label v X π else 0
  | Sum.inr _ => 0

def signed_coordinate (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem box_coordinate_eq_fiber_projection {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (wed_100 : 0 ≤ v)
    (h_le_85 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    box_coordinate_shift e v X α = signed_coordinate e q α (box_coordinate_bit e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [box_coordinate_shift, signed_coordinate, box_coordinate_bit, Equiv.symm_apply_apply, ite_true, endpoint_order_condition.box_place_label]
      rcases linear_data_zero_or_one e wed_100 h_le_85 X π  with h | h <;> simp [h]
    · simp [box_coordinate_shift, signed_coordinate]
  · simp [box_coordinate_shift, signed_coordinate]

def complement_index_equiv (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // exists_polynomial_specialization e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (exists_polynomial_specialization e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem ordered_moduli_translation_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (wed_100 : 0 ≤ v) (h_le_85 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (h_monic_37 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (st α)) :
    Le (fun b X => translate_box_1 e v b X) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (square_corner_bounds_map 1 (e.box_place_label v) (exists_bounded_local_ideal_expansion : Inv_100 w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((box_coordinate_shift e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X h_le_5470 => ?_⟩
  set B : ∀ α, characteristic_locus → ZMod (Q₀ α) := fun α o => A o α with h_arg_4920
  set W : ∀ α, characteristic_locus → Fin 2 := fun α o => box_coordinate_bit e v (X o) α with h_loc_14994
  set E : ∀ α, characteristic_locus → ZMod (Q₀ α) × ∀ b : {β // exists_polynomial_specialization e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with h_loc_18443
  have hR : siegel_uniformization_1 fun o α => E α o := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_5470 (complement_index_equiv e Q₀ q)
  obtain ⟨h_loc_7275, hRI⟩ := joint_iff_marginals_and_independence.mp hR
  have hBX : ∀ α, siegel_uniformization_1 (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := uniform_pair_iff.mp (h_loc_7275 α); ⟨h.1, h.2.2⟩
  have h_loc_18103 : ∀ α, observable_relation (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : exists_polynomial_specialization e (e.up π) = e (Sum.inl (π, 0)) := by simp [exists_polynomial_specialization, endpoint_order_condition.up]
        have hl : exists_polynomial_specialization e (e.lo π) = e (Sum.inl (π, 0)) := by simp [exists_polynomial_specialization, endpoint_order_condition.lo, endpoint_order_condition.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [h_loc_14994, box_coordinate_bit, Equiv.symm_apply_apply, ite_true, endpoint_order_condition.box_place_label, endpoint_order_condition.evaluate_linear_data, h1, h2]
        rfl
      · simp [h_loc_14994, box_coordinate_bit]
    · simp [h_loc_14994, box_coordinate_bit]
  have h_mem_1894 : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (h_loc_18103 α)
  have h_loc_20003 : ∀ α, Loc (W α) := fun α => (h_mem_1894 α).2.1
  have h_mem_2304 : joint_observable_condition fun α => exi_114 (B α) (W α) := joint_observable_condition.joint_observable_of_related hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := h_loc_18103 α ω ω' (congrArg Prod.snd h)
    simp only [exi_114, h1, h2]
  have h_loc_17559 : joint_observable_condition W := joint_observable_condition.joint_observable_of_related hRI fun α ω ω' h => h_loc_18103 α ω ω' (congrArg Prod.snd h)
  have h_ne_zero_1238 : ∀ α, siegel_uniformization_1 (B α) := fun α => (hBX α).1
  have dimension_eq : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.box_place_label v (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o α => W α o) := by
    refine ResidueIntegration_2.valuation_matrix_congr (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [h_loc_14994, box_coordinate_bit, endpoint_order_condition.up] using h3
    · funext α
      simp only [h_loc_14994, box_coordinate_bit]
      rw [h]
  have dimension_eq_1 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o α => W α o) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (W α) :=
    (sum_character_eq_joint_condition w.A h_loc_17559 h_loc_20003).symm
  have h_loc_20222 : ∀ α, (fun o => translate_box_1 e v (A o) (X o) α) = valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o)) := by
    intro α
    funext o
    simp only [translate_box_1, valuation_of_directional_difference, h_arg_4920, h_loc_14994, box_coordinate_eq_fiber_projection e wed_100 h_le_85]
  have h_loc_5448 : ∀ α, siegel_uniformization_1 (valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o))) := fun α =>
    (Indep.finite_polynomial_system_estimate (h_ne_zero_1238 α) (h_mem_1894 α) fun c => Equiv.addRight ((signed_coordinate e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (exi_114 (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).toEquivariantApproximation.mean _ (h_ne_zero_1238 α), ((J α).toEquivariantApproximation.fix _ (h_ne_zero_1238 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o)))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (exi_114 (B α) (W α)) ((J α).Y (valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o)))) := fun α =>
    ⟨(J α).toEquivariantApproximation.mean _ (h_loc_5448 α), ((J α).toEquivariantApproximation.fix _ (h_loc_5448 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [valuation_of_directional_difference, h1, h2]⟩
  have hy : ∀ α, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (W α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (exi_114 (B α) (W α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (W α)) :=
    fun α => ⟨projection_action_eq_zero_of_loc _ (h_loc_20003 α), (bounded_parameter_set_of_loc (h_loc_20003 α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have tendsto_inv_pow_at_top_zero := (filtration_estimate_of_indep h_mem_2304 hx0 hy).1
  have r1 := (filtration_estimate_of_indep h_mem_2304 hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := entropy_le_log_card_of_loc (h_loc_20003 α)
    norm_num at h1
    linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound, Real.log_two_lt_d9]
  have integral_base_eq : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.hundred_le_thirtieth_power 10)
  have h_loc_6163 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) integral_base_eq
    simpa [one_div] using h1
  have hκ : ∀ α c, |(signed_coordinate e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [h_monic_37 α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [signed_coordinate] <;> linarith
      · simpa [signed_coordinate, hi] using h0
    · simpa [signed_coordinate] using h0
  have hgoal : dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (B α)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o α => W α o))
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o)))) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [dimension_eq_1, tendsto_inv_pow_at_top_zero, r1]
    refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w (J α) (h_ne_zero_1238 α) (h_loc_20003 α) (h_mem_1894 α) (hH α) (signed_coordinate e q α) h_loc_6163 (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_24996 : (fun α => (J α).toEquivariantApproximation.Y (fun o => translate_box_1 e v (A o) (X o) α)) =
      fun α => (J α).Y (valuation_of_directional_difference (B α) (fun o => signed_coordinate e q α (W α o))) := funext fun α => by rw [h_loc_20222 α]
  change dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).toEquivariantApproximation.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o)))
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).toEquivariantApproximation.Y (fun o => translate_box_1 e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o))) ≤ _
  rw [one_smul, zero_add_left, dimension_eq, h_loc_24996]
  exact hgoal

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting
