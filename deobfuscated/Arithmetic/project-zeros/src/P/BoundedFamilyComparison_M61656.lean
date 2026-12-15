module
public import P.FinsetSumMemCone_M91349
public import P.BoundedParameterSetAtZero_M54249
public import P.SumCharacterEqJointCondition_M70864
public import P.EventFunctionalMono_M01722
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

section Laws

variable {w : com_125.FlatUltrafilterModel}

theorem bounded_family_comparison {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k} (hX : joint_observable_condition h_loc_24608)
    {x x' : κ → w.A.M.F} (hx : ∀ k, bou_100 (h_loc_24608 k) (x k) ∧ (x k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx' : ∀ k, bou_100 (h_loc_24608 k) (x' k) ∧ (x' k).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) (Z' := fun _ : characteristic_locus => ()) hX
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hX.1)) (fun k => box_cone_of_observable w.A (h_loc_24608 k))
    (fun k y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero (X := w.A.M.F) _)
    (ProjectiveKobayashiChain.bounded_parameter_set_at_zero (X := w.A.M.F) _)
  have h2 : dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := prime_power_fiber_scaling_finset_sum Finset.univ x) (y := prime_power_fiber_scaling_finset_sum Finset.univ x')
  nlinarith [sq_nonneg (dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_arg_11590)] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem bilinear_form_sum_of_orthogonal (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h_mem_481 : siegel_uniformization_1 (exi_114 B' Z)) (d : Pl ⊕ h_arg_11590 → w.A.M.F)
    (hd : ∀ x, bou_100 (fun o => split e Q (combine_residue_families_1 (B' o) (Z o)) x) (d x) ∧ (d x).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ d) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') =
      ∑ x, matrix_family_bilinear_form (d x) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => split e Q (B' o) x) := by
  set matrix_pair_compatible_1 : ∀ x : Pl ⊕ h_arg_11590, characteristic_locus → PlaneCurveAtInfinity e Q x × PlaneCurveAtInfinity e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with h_loc_3366
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((split_bijective e Q).prodMap (split_bijective e N))
  have h_le_4685 : siegel_uniformization_1 fun o x => matrix_pair_compatible_1 x o :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.ofBijective _ hΦ)) _ h_mem_481
  obtain ⟨-, h_loc_17559⟩ := joint_iff_marginals_and_independence.mp h_le_4685
  obtain ⟨h_loc_5448, -, -⟩ := uniform_pair_iff.mp h_mem_481
  have hsB : siegel_uniformization_1 fun o => split e Q (B' o) := distinct_coordinate_moduli_aux e Q h_loc_5448
  obtain ⟨h_arg_6747, h_arg_3741⟩ := joint_iff_marginals_and_independence (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have h_loc_16758 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => split e Q (B' o)) := by
    have h_loc_24996 : observable_relation (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := distance_sq_eq_height_sub (W := w.A.toNormalizedMeasureAction) h_loc_5448.1 h_loc_24996
    rw [siegel_uniformization_1.H h_loc_5448, siegel_uniformization_1.H hsB, Fintype.card_of_bijective (split_bijective e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have h_loc_18608 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => split e Q (B' o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun x => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => split e Q (B' o) x :=
    (com_125.sum_character_eq_joint_condition w.A h_arg_3741 (fun x => (h_arg_6747 x).1)).symm
  rw [h_loc_16758, h_loc_18608]
  apply ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing h_loc_17559
  · intro x
    refine ⟨ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [h_loc_3366, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [combine_residue_families_1]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [combine_residue_families_1]
      rw [h1, h2]
  · intro x
    refine ⟨ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_of_observable_relation ?_ (bounded_parameter_set_of_loc (h_arg_6747 x).1), FiniteIndexData.projection_coloring_eq_zero_2 _ (h_arg_6747 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem valuation_matrix_norm_eq_sqrt_log (B : characteristic_locus → Box Q) (hB : siegel_uniformization_1 B) :
    isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) = √(∑ α, Real.log (Q α)) := by
  have h1 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hB.1
  rw [siegel_uniformization_1.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (matrix_norm_nonneg _)]

end Laws

section RankLevelSizeBounds

theorem div_sample_lower_bound {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h_le_4595 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have form_nonneg_of_mem : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add form_nonneg_of_mem
  have h_loc_7568 : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT hle_120
  have h_ne_zero_496 : (n : ℝ) ≤ G := le_trans h_le_4595 hle_120
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne_106 : 0 ≤ G := by linarith
  have exc_101 : 0 ≤ t := by linarith
  have differential_eq : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hle_102 : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right h_ne_zero_496 (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have abv_100 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [abv_100]; nlinarith [sq_nonneg G]
        nlinarith
      have h_loc_9582 : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra h_arg_6380
  have hcon := not_le.mp h_arg_6380
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem valuation_derivation_change_le {T t o h_loc_20774 : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (h_le_8337 : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (h_loc_11725 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (h_loc_12245 : 0 ≤ h_loc_20774) (h_loc_16020 : h_loc_20774 ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + h_loc_20774 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * h_loc_20774 / t := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have exc_101 : 0 < t := by linarith
  have h_loc_22955 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_loc_18412 : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_loc_21024 : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_loc_19620 : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h_le_3781 : h_loc_20774 ≤ T := by
    have h1 : h_loc_20774 ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h_loc_12245 adj_101.le (by norm_num)).mp h1
  have hsplit : h_loc_20774 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      h_loc_20774 * o * (6 * p + 4 * i) + h_loc_20774 / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : h_loc_20774 / t * (26 * p + 44 * i) ≤ 60 * M * h_loc_20774 / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right exc_101, h_loc_19620]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have hme_102 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ pol_110 hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans h_loc_21024 h_loc_22955) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : h_loc_20774 * o * (6 * p + 4 * i) ≤ u / 100 := by
    have abv_100 : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [h_loc_19620]; linarith
    have h1 : h_loc_20774 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have h_loc_17390 : o ≤ 2 * (u / T ^ 10) := le_trans h_le_8337 (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc h_loc_20774 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul h_le_3781 h_loc_17390 ho adj_101.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end RankLevelSizeBounds

end ExtendedRiemannHypothesis_1.ModularAverages
