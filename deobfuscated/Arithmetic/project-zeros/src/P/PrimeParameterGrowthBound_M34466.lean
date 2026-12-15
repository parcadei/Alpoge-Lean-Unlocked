module

public import P.ExistsUniformFamilyConstants_M97561
public import P.SqrtSumConstMulSqrtSq_M69331
public import P.UltrascaleModularBounds_M00699
public import P.SeparatedScaleHeightBound_M19922
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticBoundsWeightedProduct_M05874
public import P.ModularRootArrayBound_M89714

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueConfigurations

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel}

def swap_residue_indices (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def invariant_siegel_power (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : Inv_100 w (Box q)) :
    Inv_100 w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  FiniteIndexData.exi_108 (swap_residue_indices N q) (FiniteIndexData.uniform_fibers_of_equiv (swap_residue_indices N q)) (reindex_siegel_family N y)

theorem sqrt_sum_const_mul_sqrt_sq (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem billion_mul_le_seventh_power {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have abv_100 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right abv_100 (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem weighted_sum_le_of_margin {n M Θ ε o L : ℝ} (form_nonneg_of_mem : 0 ≤ n) (first_period_eq : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1) (h_lt_325 : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have h_mem_1607 : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have h_le_7479 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have polynomial_differentiation : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have h_ne_zero_925 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) h_mem_1607 h_le_7479 (by linarith)
  have h_loc_13632 : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right h_ne_zero_925 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, polynomial_differentiation, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL h_lt_325 (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem minpoly_nat_degree_le_finrank_adjoin {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (log_height_linear_family : 0 ≤ h) (adj_101 : 0 ≤ T) (h_loc_17465 : N ≤ T) (h_loc_17854 : D ≤ h * Θ)
    (h_loc_102 : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_loc_17465 h_loc_17854 hD0 adj_101) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left h_loc_102 (mul_nonneg adj_101 log_height_linear_family)
    _ = h * T ^ 2 := by ring

theorem prime_parameter_growth_bound {h T Θ : ℝ} (pol_110 : 1 ≤ T) (hh : T ^ 10 ≤ h) (h_loc_16353 : Real.log (h * T) ≤ Θ)
    (h_ne_zero_522 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have adj_101 : 0 < T := by linarith
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos adj_101 _) hh
  have h_le_6265 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) adj_101.ne']
    linarith
  have abv_100 : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left h_le_6265 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := abv_100.trans hh

theorem rational_box_error_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → RootEnumerationCertificate}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : RationalBoxApproximation w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (hlt_103 : 0 ≤ η) (J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η P α))
    (h_cont_47 : SquareCornerBounds (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)
      (η * Real.sqrt (Fintype.card τ)))
    (X : characteristic_locus → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : siegel_uniformization_1 X) :
    dist ((invariant_siegel_power N s.y).Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : characteristic_locus → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : siegel_uniformization_1 V :=
    uniformization_comp_1 (box_slices_padic_condition N (q := q)) _
      (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (swap_residue_indices N q)) X hX)
  have h1 : dist ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V)
      ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    SquareCornerBounds.wei_100 (fun _ : Fin N => s.mab_100) V hV
  have h2 : dist ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V)
      ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    SquareCornerBounds.wei_100 (fun _ : Fin N => h_cont_47) V hV
  have h3 := WeightResidueSets.modular_root_array_bound N J X hX
  rw [sqrt_sum_const_mul_sqrt_sq N _ hε0] at h1
  rw [sqrt_sum_const_mul_sqrt_sq N _ hlt_103] at h2
  change dist ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((Inv_100.wei_100 fun _ : Fin N => s.y).Y V)
    ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V)
    ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V)
  rw [dist_comm ((Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem exists_modular_root_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → RootEnumerationCertificate} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      cartier_image_condition (invariant_siegel_power N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η P α)) (X : characteristic_locus → ∀ k : τ × Fin N, ZMod (q k.1)), siegel_uniformization_1 X →
        dist ((invariant_siegel_power N s.y).Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, dist_le_of_observable_family_close s.y S Λ em → dist_le_of_observable_family_close (invariant_siegel_power N s.y) S (N * Λ) (N * em) := by
  obtain ⟨h_arg_12463, C₁, PeriodGrowthBounds, -, Hn⟩ := exists_uniform_family_constants hH
  obtain ⟨h_arg_14243, C₂, ChainMatrixConditions, -, h_arg_3279⟩ := exists_uniform_ultrascale_family_constants hH
  obtain ⟨h_arg_10857, transform_lift_condition_1⟩ := ultrascale_modular_bounds 10
  refine ⟨max h_arg_12463 (max h_arg_14243 h_arg_10857), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, h_loc_12894⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_arg_12657⟩ := h_arg_3279 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_arg_9264⟩ := transform_lift_condition_1 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x h_arg_11094 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP h_le_6669 hlo_118 h_loc_5105 hD0 h_loc_17854 h_le_1001 h_le_8337 hε0 congruent_one_pow h_le_7624 h_loc_17465 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have nor_101 : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hlo_110 : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have integral_finset : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have finite_group_eq : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have matrix_geometry_identity : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := ScaleStepHypotheses.mono hx hc1 integral_finset le_rfl hS
  have h_le_2559 := ScaleStepHypotheses.mono hx nor_101 finite_group_eq le_rfl hS
  have h_finite_53 := ScaleStepHypotheses.mono hx hc3 matrix_geometry_identity le_rfl hS
  obtain ⟨-, -, -, h_arg_13534, h_le_6472, env, hr, -, -, h_loc_2794⟩ := h_arg_9264 hx h_finite_53
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have h_loc_20499 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have h_loc_14937 : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 hlo_110).trans hS.step.pow_le
  have h_le_7007 : Θ ≤ Θ ^ 7 := le_self_pow₀ h_le_5806 (by norm_num)
  have h_loc_102 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (billion_mul_le_seventh_power h_loc_7234).trans h_loc_14937
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_474 : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_lt_858 : Real.log sc.T ≤ Θ := env.scaled_log_sq_le.trans h_le_881
  have hTY : sc.T ≤ sc.Y := by
    have h_loc_14470 : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_2794
      nlinarith
    linarith
  have h_loc_3706 : 1 ≤ Real.log sc.Y := h_le_474.trans (Real.log_le_log adj_101 hTY)
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_3706 (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.log_scale_1]
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos adj_101 _) h_loc_2794
  have h_le_6554 : o ≤ 1 := h_le_8337.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  have h_le_1310 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have log_size_le : (N : ℝ) ≤ sc.T := h_loc_17465.trans h_le_1310
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => rational_box_error_bound N s hε0 hS.inv_sq_pos.le J (h_arg_12657 hx h_le_2559 hmn hP h_le_6669 J s.ζ) X hX, ?_⟩
  ·
    have h_loc_6445 := h_loc_12894 (q := q) hx hSn hmn hP h_le_6669 h_le_1001 h_le_8337 hε0 s
    have h_loc_14326 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have h_loc_9999 : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := minpoly_nat_degree_le_finrank_adjoin hD0 log_height_linear_family.le adj_101.le log_size_le h_loc_17854 h_loc_102
    have h_mem_710 : R ^ 2 ≤ N := (pow_le_pow_left₀ hlo_118 h_loc_5105 2).trans h_le_7624
    have hRT : R ≤ sc.T := by linarith
    have h_loc_22492 := separated_scale_height_bound hr hRT log_size_le h_loc_9999 s.rat h_loc_6445 h_mem_710 h_loc_14326
    have h_loc_8793 := cartier_image_reindex (FiniteIndexData.uniform_fibers_of_equiv (swap_residue_indices N q))
      (cartier_image_reindex (box_slices_padic_condition N (q := q)) h_loc_22492)
    refine cartier_image_condition_mono h_loc_8793 ?_ ?_ le_rfl
    · have hlo_102 := weighted_sum_le_of_margin (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) h_loc_7234 h_loc_1916 h_loc_20499 hε0 congruent_one_pow
        h_le_1001 h_le_6554 (by linarith) h_lt_858
      have lie_103 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left hlo_102 lie_103
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := prime_parameter_growth_bound pol_110 h_loc_2794 (hS.hT.trans h_le_881) h_lt_858 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact analytic_matrix_bounds_map_1 _ (analytic_matrix_bounds_map_1 _ (ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1.analytic_bounds_weighted_product (N := N) (F := fun _ => s.y) fun _ => hm))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueConfigurations

end
