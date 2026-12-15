module

public import P.PrimeResidueTransform_M13618
public import P.UniformizationOfBasisImages_M56627
public import P.FamilyBoundSmulOfLe_M95202
public import P.FamilyBoundSmulOfLe_M23702
public import P.ScaleErrorLeHalfInv_M86967

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularPeriodPairs

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17 ExtendedRiemannHypothesis_1.Pair

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem two_inv_sqrt_le {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have integral_polynomial_hypothesis_of_aux_conditions : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  have evr_100 := absorb_constant_into_power (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem three_errors_le_rpow {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have spe_100 : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [spe_100]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add adj_101, Real.rpow_sub adj_101, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le, mul_assoc, ← Real.rpow_add adj_101]
    norm_num
  have evr_100 := absorb_constant_into_power (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have blm_100 := absorb_constant_into_power (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have def_100 := absorb_constant_into_power (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem invariant_pair_family_bound_1 {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    (hst : ∀ α, nonnegative_function_family_bound sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) :
    sc.ω.hol_101 (prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 8) fun P =>
      ∀ E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
        (∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.map_105 P (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A)))
          ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  classical
  obtain ⟨continuous_matrix_eq_2, h_loc_24771, h_le_8048⟩ := aev_102
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) continuous_matrix_eq_2
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_loc_22791
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_loc_17518
  have harnack_imaginary_part : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2) (by norm_num)
  have h_loc_24857 : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [ExtendedRiemannHypothesis_1.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have h_le_4907 := sc.tau_pos
  have h_loc_19448 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.exists_computable_growth_exponent P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := h_loc_24771
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω
    (pair_approx_log_bound ⟨continuous_matrix_eq_2, h_loc_24771, h_le_8048⟩ v ρ₀ hρ J exh_100 hnm X A h_loc_12507)
    (pair_approx_card_bound ⟨continuous_matrix_eq_2, h_loc_24771, h_le_8048⟩ v J hnm X A h_loc_12507)) (by simpa [prime_power_residue_family_condition.neg_mul_error_bound] using two_inv_sqrt_le continuous_matrix_eq_2) ?_
  rintro P h_loc_14536 ⟨integral_finset, finite_group_eq⟩ E hE h_loc_16937
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
  obtain ⟨E₁, h_loc_14311, h_arg_9041, h_arg_14178⟩ := residue_value_ne_base X A h_loc_12507 E hE h_loc_16937
  obtain ⟨h_loc_9427, hA, -⟩ := uniform_pair_iff.1 h_loc_14311
  have h_ne_zero_1014 := uniformization_of_basis_images v h_loc_14311
  obtain ⟨hI, hU⟩ := siegel_uniformization_trace_family h_ne_zero_1014
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun α o => marked_residue_transform v (E₁ o) α + κ α (A o α)
  have h_loc_19829 : ∀ α, siegel_uniformization_1 (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := uniform_pair_iff.1 (hU α)
    exact (Indep.finite_polynomial_system_estimate hF hi fun c => Equiv.addRight (κ α c)).1
  have h_loc_20721 : ∀ α, thi_100 (fun o => E' α o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o' => residue_translate (A o') (fiber_weight_transform v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := marked_fiber_residue_bound v wed_100 X A h_loc_12507 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) h_arg_14178 α
    refine le_trans h (sum_error_le_scale_power continuous_matrix_eq_2 h_loc_17518 h_le_8048 sc.ramification_index_pos sc.tau_eq_1 ?_ ?_)
    · have h_loc_24018 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right h_loc_24857 h_loc_24018) (by positivity) (by positivity)
    · have h_loc_7882 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [h_loc_22791]
      have hlo_156 : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg adj_101.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ h_loc_7882]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [hlo_156]; ring
  have size_le_theta_pow : ∀ α, dist (w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α))
      (w.con_100 P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => finite_group_eq α (E' α) (h_loc_19829 α) (h_loc_20721 α)
  have h_loc_13737 := (joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (h_loc_13737.1 α).1
  have h_le_3124 : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • w.con_100 P sc.n (g α) (E' α)) ⊞₂
        exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀) =
      (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => sum_filtration_increments (w.sys P h7) sc.n (ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        exists_iterate_close_to_constant (w.core P).W' (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀)) := by
    rw [Core.map_pair_add, com_125.map_finset_sum_2 (w.core P), com_125.core_approximation_eq _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
    rw [Cone.sum_filtration_increments_smul (w.sys P h7) (hst α) _ (h_loc_19829 α), Core.map_nnreal_smul]
  have h_le_5300 := bounded_prime_power_profile (w := w) P h7 sc.n ρ₀ hst hg (fun o => marked_residue_transform v (E₁ o)) A hI hU κ
  have h_loc_22107 := uniform_prime_power_profile (w := w) P h7 sc.n v ρ₀ hst E₁ h_loc_9427 A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have h_loc_24018 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (scaled_error_le_negative_power continuous_matrix_eq_2 h_loc_17518 h_le_8048 sc.ramification_index_pos sc.tau_eq_1 h_le_4907)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have h_loc_8911 : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2) (by norm_num)
  have hD := uniform_sign_order_estimate (w := w) P sc.n v (radius_weighted_sign_order_data ρ₀ g) (fun φ i => family_bound_smul_of_le (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [radius_weighted_sign_order_data, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [ExtendedRiemannHypothesis_1.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E h_loc_9427 hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' h_loc_8911) h_arg_9041
  have h12 : dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α •
        w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α)) ⊞₂
          exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀))
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • w.con_100 P sc.n (g α) (E' α)) ⊞₂
        exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α •
            w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α))
            (ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • w.con_100 P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [MetricCone.dist_smul_smul]
          exact mul_le_mul (hwt α) (size_le_theta_pow α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [h_loc_22791]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have h_loc_12469 : dist ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E₁ v ⊞₂ prime_residue_transform P ρ₀ A))
      ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A)) ≤
      dist ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E₁ v))
        ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v)) := by
    rw [Core.map_pair_add, Core.map_pair_add]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have h_loc_15951 : prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • w.con_100 P sc.n (g α) (E' α)) ⊞₂
        exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀) =
      (w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E₁ v ⊞₂ prime_residue_transform P ρ₀ A) :=
    h_le_3124.trans ((congrArg (w.core P).exi_102 h_le_5300).trans (congrArg (w.core P).exi_102 h_loc_22107.symm))
  have h_le_110 : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := lex_error_le_negative_power continuous_matrix_eq_2 h_loc_17518 (by positivity) ht' h_le_110 (h_loc_19448 P h_loc_14536)
  have h_loc_15075 : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ h_loc_24857
    rw [h_loc_22791, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      int_to_lex_product ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have h_loc_8506 : 0 ≤ int_to_lex_product ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * int_to_lex_product ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [h_loc_15951] at h12
  have hfin := three_errors_le_rpow continuous_matrix_eq_2 h_loc_17518 integral_finset h12 (le_trans (le_trans h_loc_12469 hD) hz)
  have h_loc_16003 := dist_triangle4 (w.A.map_105 P (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A)))
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α •
        w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α)) ⊞₂
          exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀))
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => ExtendedRiemannHypothesis_1.Pair.wt ρ₀ α • w.con_100 P sc.n (g α) (E' α)) ⊞₂
        exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (ExtendedRiemannHypothesis_1.Pair.wt ρ₀))
    ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A))
  rw [h_loc_15951] at h_loc_16003
  have spe_100 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [spe_100]
  exact h_loc_16003.trans hfin


end ExtendedRiemannHypothesis_1.complex_period_condition.ModularPeriodPairs
