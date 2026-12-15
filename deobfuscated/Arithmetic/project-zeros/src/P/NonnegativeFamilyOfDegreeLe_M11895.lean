module
public import P.PairCoordinateInjective_M82874
public import P.ExistsResidueBasisLifts_M87870
public import P.ExistsFilteredSectionOfDegreeZero_M43283
public import P.FamilyBoundComponent_M28500
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
open ExtendedRiemannHypothesis_1.PrimeMass_7 com_125.Cone

private theorem nonnegative_family_of_degree_le {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : nonnegative_function_family_bound m a) (hmn : m ≤ n) : nonnegative_function_family_bound n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem large_scale_endpoint_estimate (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      sc.ω.hol_101 (1 / 4) fun P =>
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
          (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) ω) ≤ sc.τ) →
          matrix_family_bilinear_form (w.A.map_105 P ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
          (fun o => combine_residue_families_1 (B' o) (Z o)))) (witt_lift_matrix_condition (w.A.res P) B') ≤
            matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (finite_ball_profile_1 g m l L) (E α)) (witt_lift_matrix_condition (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.exists_residue_basis_lifts c₁
  refine ⟨max cS 1, fun c hc w sc g h_le_8075 hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi h_loc_12016 J k ν hν hk h_mem_1543
    h_arg_2908 σ' hσ h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs h_le_8393 B' Z h_mem_481 => ?_⟩
  have h_mem_621 : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) :=
    ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 ExtendedRiemannHypothesis_1.BlockNormalForm.combine_residue_coordinates_spec _ h_mem_481
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := h_le_8075.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have weight_difference_bound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.mul_weight_bound ()
    have h_ne_zero_173 : 0 ≤ H := by linarith [hCS.one_le_height_3]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h_ne_zero_173) (Nat.cast_nonneg _)
    exact h3.trans h1
  have h_loc_20222 := hS0 c h_mem_621 e J hν hk h_mem_1543 hCS.one_le_height_3 h_arg_2908 hCS.finite_measure_eq weight_difference_bound σ' hσ hΛ R hR1 h_le_389 s hs h_le_8393 h_le_8075.1.1 _ hB
  have hlo_168 := finite_ball_log_height_estimate c hc1 sc g h_le_8075 ν hν h_mem_1543 hCS.one_le_height_3 hCS.finite_measure_eq h_arg_2908 s hs h_le_8393
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ h_loc_20222 hlo_168) (by norm_num) fun P _ hP E h_loc_22855 h_arg_6789 => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_loc_16300 : prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) := ⟨h_loc_22855, h_arg_6789⟩
  have h_inj_110 : Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : prime_field_alg_closure P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have h_loc_7690 : ∀ α, nonnegative_function_family_bound sc.n (st α) := fun α => nonnegative_family_of_degree_le (hCS.concatenate_intervals α) hCS.depth
  obtain ⟨ind_103, h_arg_4815⟩ := exists_filtered_section_of_degree_zero w P h7 e h_loc_7690 hCS.energy_gap_le_perturbed_norm_sq ν σ' s h_loc_22855
  have hd := hP1 E h_loc_16300 h_inj_110 hsK _ ind_103
  rw [h_arg_4815] at hd
  have h_loc_20694 : Loc B' := (siegel_uniformization_1.exists_level_three_translate h_mem_481).1
  set X := w.A.map_105 P ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
    (fun o => combine_residue_families_1 (B' o) (Z o))) with hX
  set y := prime_power_place_element w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).exi_102 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν) y
    (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s))) with h_loc_21456
  have h_loc_20135 : matrix_family_bilinear_form X (witt_lift_matrix_condition (w.A.res P) B') ≤ matrix_family_bilinear_form Y (witt_lift_matrix_condition (w.A.res P) B') + dist X Y * isi_100 (witt_lift_matrix_condition (w.A.res P) B') := by
    have h4 := pairing_sub_profile_bound (witt_lift_matrix_condition (w.A.res P) B') X Y
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) B') X, matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have h_loc_4929 : matrix_family_bilinear_form Y (witt_lift_matrix_condition (w.A.res P) B') = matrix_family_bilinear_form (((k : ℝ≥0) * σ')⁻¹ • real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν) y
      (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s)) (witt_lift_matrix_condition (w.core P).W' B') := by
    rw [h_loc_21456, ← (w.core P).map_nnreal_smul, ← (w.core P).map_valuation_matrix_of_loc h_loc_20694, ((w.core P).preserves_pairing_and_invariant _ _).1]
  have h_mem_1098 : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have h_mem_156 : nonnegative_function_family_bound sc.n (finite_ball_profile_1 g m l L) := family_bound_component hCS.depth h_mem_1098
  have hle : ∀ α j μ, st α j μ ≤ finite_ball_profile_1 g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.concatenate_intervals α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [finite_ball_profile_1, bal_100, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := endpoint_nonnegative_family_bound (w.sys P h7) w.exists_int_of_linear_tests e h_loc_7690 hCS.energy_gap_le_perturbed_norm_sq h_mem_156 hle hsupp ν hk hinj σ' hσ h_loc_18522 h_loc_7430 s
    (E := fun ω α => E α ω) h_loc_22855 h_loc_20694
  have h_loc_6740 : (w.core P).exi_102 (homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => finite_ball_profile_1 g m l L) fun ω α => E α ω) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (finite_ball_profile_1 g m l L) (E α) := by
    rw [homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    simp [FlatUltrafilterModel.con_100, h7]
  have height_bound_scaled_monomial : matrix_family_bilinear_form Y (witt_lift_matrix_condition (w.A.res P) B') ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (finite_ball_profile_1 g m l L) (E α))
      (witt_lift_matrix_condition (w.A.res P) B') := by
    rw [h_loc_4929, ← h_loc_6740, ← (w.core P).map_valuation_matrix_of_loc h_loc_20694, ((w.core P).preserves_pairing_and_invariant _ _).1]
    exact hfr
  have h_loc_6445 : isi_100 (witt_lift_matrix_condition (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : isi_100 (witt_lift_matrix_condition (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [local_value_sq_eq h_loc_20694, (siegel_uniformization_1.exists_level_three_translate h_mem_481).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (matrix_norm_nonneg _)]
  have h_le_6533 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * isi_100 (witt_lift_matrix_condition (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have h_le_6587 : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * isi_100 (witt_lift_matrix_condition (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd h_loc_6445 (matrix_norm_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_6587 (Real.sqrt_nonneg _)
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12
