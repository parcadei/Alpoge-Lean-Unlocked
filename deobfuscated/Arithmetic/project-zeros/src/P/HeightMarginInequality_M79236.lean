module
public import P.SiegelScaleEstimate_M48164
public import P.SiegelEstimateOutsideException_M28366
public import P.CardCarryPairsLe_M93660
public import P.UniformizationAddLeft_M43040
public import P.CharacteristicFamilyPostcomp_M74020
public import P.ScaleProductLeLambda_M61645
public import P.BilinearFormEqZero_M77644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeIdealMeasure
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem height_margin_inequality {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_loc_20097 : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos adj_101 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast adj_101.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast adj_101.le]; congr 1; norm_num
  have abv_100 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast adj_101.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_le_1654 : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_loc_21736 : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) h_loc_20097
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← abv_100]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have shifted_commutator_sandwich_eq_zero : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left h_le_1654 hsq; nlinarith
  have mul_106 : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem large_modulus_observable_bound (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_2368 : τ' ≤ sc.τ)
    (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_4437 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : Inv_100 w (∀ α, ZMod (Q α))} {y : Inv_100 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le combine_residue_families_1 ξ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ sc.G sc.G o) (hyR : FiniteIndexData.cartier_image_condition y sc.G sc.G o)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_2080 : ∀ P, Eqv (h_loc_14195 P)) (h_loc_18099 : ∀ P, Eqv (yp P)) (hξ : siegel_scale_estimate sc τ' ξ h_loc_14195 ε) (hy : siegel_scale_estimate sc τ' y yp ε) :
    sc.ω.hol_101 (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 1) fun P => observable_family_close (δ + 4 * ε + 4 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 1) (h_loc_14195 P)
      (fun E => prime_power_fiber_scaling_finset_sum Finset.univ (fun α => θ • witt_lift_matrix_condition (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, h_le_8020, -⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (Q α)) (Z := fun _ : characteristic_locus => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_loc_11378 Z₀ h_le_8020
    exact dist_nonneg.trans hz
  have h_loc_15008 := height_margin_inequality hT.1 ho
  have pol_110 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω
    (PrimeDistribution_1.siegel_estimate_outside_exception h_mem_2080 hξ) (PrimeDistribution_1.siegel_estimate_outside_exception h_loc_18099 hy))
    (configuration_space.fixed_pair_decomposition_bound hT h_cont_80 hlq θ hθ ho h_loc_11378 hyR)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P h_loc_14536 ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with h_arg_5314
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [h_arg_5314]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
  have h_loc_6344 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.linear_count_le_log_cube]
  have hτ1 : τ' ≤ 1 := h_mem_2368.trans (sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le (by linarith)) h_loc_6344))
  have h_ne_zero_449 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_ne_zero_368 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_loc_19535 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_ne_zero_368 α])
  have parabolic_lie_automorphism_iff_real : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_ne_zero_449 α)]; nlinarith [hq α]
  have h_loc_17958 : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_ne_zero_449 α) (h_loc_19535 α)).trans (parabolic_lie_automorphism_iff_real α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_ne_zero_368 α])]; nlinarith [hQ α]
  have h_le_2804 : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := parabolic_lie_automorphism_iff_real α
      rw [div_le_iff₀ (h_ne_zero_449 α)] at this
      nlinarith [h_ne_zero_449 α]
    exact_mod_cast h1
  have h_le_2203 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_loc_19535 α
  have : NeZero m := ⟨by rw [h_arg_5314]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, matrix_bound_le_polynomial_bound, uni_109, T, h_le_5470, hE, h_loc_3274, h_loc_16937, h_mem_1776, h_le_4120, h_loc_10148, h_finite_46, h_arg_7378⟩ :=
    configuration_space.exists_residue_digit_decomposition (Q := Q) m h_le_2804 h_le_2203
  have hA : siegel_uniformization_1 A := siegel_uniformization_fst_of_prod_1 h_le_5470
  have hX : siegel_uniformization_1 X := uniformization_right h_le_5470
  have hA' : siegel_uniformization_1 fun o => combine_residue_families_1 (A o) (X o) := (ModularMeasureBounds.exists_uniform_residue_extension 1 h_le_5470).1
  have hKP : ∃ a : prime_field_alg_closure P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine FiniteFieldMeasure.uniformization_distance_transfer (h_mem_2080 P) (configuration_space.equivariant_sum_coordinates θ (h_loc_18099 P)) hE ?_
  rw [configuration_space.uniform_digit_pair hKP (w.core P) hE h_le_4120 h_loc_10148 (h_mem_2080 P) (h_loc_18099 P) θ]
  have d1 := g1 _ hA' _ (FiniteFieldMeasure.uniformization_add_left hE) fun α => (h_mem_1776 α).trans (by linarith [h_loc_17958 α, parabolic_lie_automorphism_iff_real α, hwr α])
  have d2 := g1 A hA matrix_bound_le_polynomial_bound (siegel_uniformization_fst_of_prod_1 hE) fun α => (h_loc_3274 α).trans (by linarith [h_loc_17958 α, parabolic_lie_automorphism_iff_real α])
  have d3 := g2 X hX uni_109 (uniformization_right hE) fun α => (h_loc_16937 α).trans (by linarith [parabolic_lie_automorphism_iff_real α])
  have bounded_polynomial_projection := (configuration_space.uniform_of_digit_decomposition (w.A.res P) hKP hX h_loc_10148 h_finite_46 h_arg_7378 h_le_2804 θ).trans
    (configuration_space.small_modulus_ratio_estimate hT h_cont_80 hlq (fun α => (parabolic_lie_automorphism_iff_real α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X h_le_5470
  have tan_101 := hle.2 A X h_le_5470
  have matrix_submodule_bound_combined : dist (w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂
      (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X))
      (w.A.map_105 P (ξ.Y A ⊞₂ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X)) ≤ δ :=
    (w.dist_residue_map_le_1 P _ _).trans (by rw [dist_comm]; exact tan_101)
  set ThetaOrbitSeparation := exists_iterate_close_to_constant (w.A.res P) (fun α => exi_114 (fun o => uni_109 o α) (fun o => T o α)) (fun _ => θ)
  set analytic_polynomial_indices := exists_iterate_close_to_constant (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.map_105 P (ξ.Y fun o => combine_residue_families_1 (A o) (X o))
  set a := w.A.map_105 P (ξ.Y A)
  set b := w.A.map_105 P (y.Y X)
  set i' := (w.core P).exi_102 (h_loc_14195 P fun o => matrix_bound_le_polynomial_bound o + uni_109 o)
  set i := (w.core P).exi_102 (h_loc_14195 P matrix_bound_le_polynomial_bound)
  set j := (w.core P).exi_102 (yp P uni_109)
  have u1 := MetricCone.dist_translate_scaled_sum i' (ThetaOrbitSeparation ⊞₂ j) a' (analytic_polynomial_indices ⊞₂ b)
  have mem_subfield_of_algebraic_sequence := MetricCone.dist_translate_scaled_sum a (analytic_polynomial_indices ⊞₂ b) i (ThetaOrbitSeparation ⊞₂ j)
  have triple_sub_one_mul_eq_zero := MetricCone.dist_translate_scaled_sum ThetaOrbitSeparation j analytic_polynomial_indices b
  have u4 := MetricCone.dist_translate_scaled_sum analytic_polynomial_indices b ThetaOrbitSeparation j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have curve_point_vanishing_of_fiber_hypotheses : dist j b = dist b j := dist_comm _ _
  have curve_point_bound_of_auxiliary_bounds : dist analytic_polynomial_indices ThetaOrbitSeparation = dist ThetaOrbitSeparation analytic_polynomial_indices := dist_comm _ _
  have eval2_smul_of_is_homogeneous : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.map_105 P (ξ.Y (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂
      (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X) with hR'
  set R := w.A.map_105 P (ξ.Y A ⊞₂ (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : σ => Inv_100.differential_height_data_of_coordinates_2 θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) (a' ⊞₂ (analytic_polynomial_indices ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm ThetaOrbitSeparation analytic_polynomial_indices]
  have s2 : dist (a' ⊞₂ (analytic_polynomial_indices ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have mul_vec_eq_zero_of_det_ne_zero : dist R R' ≤ δ := by rw [dist_comm]; exact matrix_submodule_bound_combined
  have determinant_product_equations_of_pos : dist R (a ⊞₂ (analytic_polynomial_indices ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have det_102 : dist (a ⊞₂ (analytic_polynomial_indices ⊞₂ b)) (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) ≤ _
  have shifted_commutator_sandwich_eq_zero := dist_triangle (i' ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) (a' ⊞₂ (analytic_polynomial_indices ⊞₂ b)) (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j))
  have mul_106 := dist_triangle (a' ⊞₂ (analytic_polynomial_indices ⊞₂ b)) R' (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := dist_triangle R' R (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j))
  have scaled_product_le_scaled_sq := dist_triangle R (a ⊞₂ (analytic_polynomial_indices ⊞₂ b)) (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j))
  have connected_invariant_open_comparison : dist R' R ≤ δ := by rw [dist_comm]; exact mul_vec_eq_zero_of_det_ne_zero
  have card_orthogonal_set_le : dist (i' ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) (i ⊞₂ (ThetaOrbitSeparation ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have h_loc_24037 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end ExtendedRiemannHypothesis_1.Full_1.PrimeIdealMeasure
