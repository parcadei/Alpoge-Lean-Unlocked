module

public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
public import P.ProductMeasureIndependence_M99286
public import P.PointwiseSumMem_M44625
public import P.UniformizationLocalTestBound_M41152
public import P.HeightScaleInterpolation_M78288

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFunctions

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

theorem log_card_box_prod {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem finite_ball_integral_estimate {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    [DecidableEq σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log lie_103 (le_trans (le_mul_of_one_le_right lie_103.le (one_le_pow₀ pol_110)) (hC.hundred_le_Q α))

theorem finite_ball_moment_estimate {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590]
    [Fintype σ] [DecidableEq σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q Hc)
    (w : com_125.FlatUltrafilterModel) {Γ : Type} {B' : characteristic_locus → Box Q} {Z : characteristic_locus → Box N} (h_mem_481 : siegel_uniformization_1 (exi_114 B' Z)) {V : characteristic_locus → Γ}
    (hV : observable_relation V (exi_114 B' Z)) : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [local_value_sq_eq (h_mem_481.1.smooth_curve_pair_function hV)]
  refine ((entropy_le_of_observable h_mem_481.1 hV).trans_eq h_mem_481.H).trans ?_
  rw [log_card_box_prod]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => finite_ball_integral_estimate hC α
  linarith

theorem exists_measure_scale_threshold_2 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤ stage_measure_bound sc.n st + (sc.T ^ c₁)⁻¹ ∧
      isi_100 ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z)) ^ 2 ≤
        2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e 0 Z) (shift_box_coordinates e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e 1 Z) (shift_box_coordinates e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ModularBlockMeasures.uniformization_local_test_bound (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z h_mem_481
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ pol_110 (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) adj_101.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
  set lift_period_matrix : ∀ α, Inv_100 w (ZMod (Q α)) := fun α => (J α).toEquivariantApproximation.toInv_100 with h_ne_zero_1153
  set X : characteristic_locus → Box Q := fun o => combine_residue_families_1 (B' o) (Z o) with h_mem_1673
  have hX : siegel_uniformization_1 X := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec (exi_114 B' Z) h_mem_481
  set Y : characteristic_locus → Box Q := fun o => e.finite_polynomial_system_estimate u (X o) with h_le_8416
  have hY : siegel_uniformization_1 Y := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) X hX
  have hU : ∀ α, siegel_uniformization_1 fun o => Y o α := fun α => (joint_iff_marginals_and_independence.mp hY).1 α
  have h_loc_11213 : (siegel_family_product e lift_period_matrix u).Y X = ExtendedRiemannHypothesis_1.ModularBlockMeasures.pointwise_sum_mem (Finset.univ : Finset σ).toList (fun α => (lift_period_matrix α).Y (fun o => Y o α)) := rfl
  have hsq : isi_100 ((siegel_family_product e lift_period_matrix u).Y X) ^ 2 = ∑ α, isi_100 ((lift_period_matrix α).Y (fun o => Y o α)) ^ 2 := by
    rw [h_loc_11213, ExtendedRiemannHypothesis_1.ModularBlockMeasures.bounded_list_of_coordinates hY _ (fun α => (lift_period_matrix α).mean _ (hU α)) (fun α => (lift_period_matrix α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : isi_100 ((siegel_family_product e lift_period_matrix u).Y X) ^ 2 ≤ stage_measure_bound sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, isi_100 ((lift_period_matrix α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (profile_comparison sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = stage_measure_bound sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ stage_measure_bound sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 = ∑ α, Real.log (Q α) :=
    ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages.local_test_of_valuation_matrix w B' Z h_mem_481
  have h_loc_6181 : (product_box_family e lift_period_matrix u N).Y (exi_114 B' Z) =
      (siegel_family_product e lift_period_matrix u).Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := rfl
  have h2 : isi_100 ((product_box_family e lift_period_matrix u N).Y (exi_114 B' Z)) ^ 2 ≤
      2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [h_loc_6181, one_smul]
    have ha := MetricCone.matrix_norm_nonneg ((siegel_family_product e lift_period_matrix u).Y X)
    have hb := MetricCone.matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have hle : isi_100 ((siegel_family_product e lift_period_matrix u).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
        isi_100 ((siegel_family_product e lift_period_matrix u).Y X) + isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
      have h := dist_translate_scaled_sum ((siegel_family_product e lift_period_matrix u).Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') 0 0
      rw [box_zero_eq_top] at h
      exact h
    have hs : isi_100 ((siegel_family_product e lift_period_matrix u).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 ≤
        (isi_100 ((siegel_family_product e lift_period_matrix u).Y X) + isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ^ 2 :=
      pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) hle 2
    nlinarith [sq_nonneg (isi_100 ((siegel_family_product e lift_period_matrix u).Y X) - isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'))]
  have h_loc_24996 : ∀ v : ℤ, observable_relation (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')) (exi_114 B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have int_109 : Z o = Z o' := congrArg Prod.snd h
    show (shift_box_coordinates e v Z o, shift_box_coordinates e v B' o) = (shift_box_coordinates e v Z o', shift_box_coordinates e v B' o')
    unfold shift_box_coordinates
    rw [hB, int_109]
  exact ⟨h1, h2, finite_ball_moment_estimate hC w h_mem_481 (h_loc_24996 0), finite_ball_moment_estimate hC w h_mem_481 (h_loc_24996 1)⟩

theorem short_support_estimate {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, nonnegative_function_family_bound m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : stage_measure_bound n st ≤ Fintype.card σ * m := by
  have exists_root_action_scalar : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with h_loc_4268
    have h_loc_12016 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have harnack_imaginary_part : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_loc_12016,
            integral_inv_of_pos hlo (hlo.trans_le h_loc_12016)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le h_loc_12016) hlo)
      _ ≤ 1 := by
          have h_loc_4145 : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have algebraic_of_unique_normalization : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, profile_comparison n (st α) (st α) ≤ m := by
    intro α
    unfold profile_comparison
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact exists_root_action_scalar α j
          · rw [algebraic_of_unique_normalization α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold stage_measure_bound
  calc ∑ α, profile_comparison n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem large_scale_frame_bound :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B') =
          lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')) ∧
        w.WeightedFiberEstimate (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z h_mem_481 v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hR.2.2.2.1
  have h_le_3649 : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, h_loc_10636⟩ := uniform_pair_iff.1 h_mem_481
  have hgV : observable_relation (shift_box_coordinates e v Z) Z := fun o o' h => by
    show shift_box_coordinates e v Z o = shift_box_coordinates e v Z o'
    unfold shift_box_coordinates
    rw [h]
  have h_loc_5933 : observable_relation (shift_box_coordinates e v B') B' := fun o o' h => by
    show shift_box_coordinates e v B' o = shift_box_coordinates e v B' o'
    unfold shift_box_coordinates
    rw [h]
  have h_ne_zero_128 : observable_relation (shift_box_coordinates e v Z) (exi_114 B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have h_loc_3238 : observable_relation (shift_box_coordinates e v B') (exi_114 B' Z) := fun o o' h => h_loc_5933 o o' (congrArg Prod.fst h)
  have hind : Indep (shift_box_coordinates e v Z) (shift_box_coordinates e v B') := h_loc_10636.symm.mono hgV h_loc_5933
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_loc_17890 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have h_le_2196 : H (exi_114 B' Z) ≤ sc.T ^ 2 := by
    rw [h_mem_481.H, log_card_box_prod]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => finite_ball_integral_estimate hC α
    linarith
  have hA := ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2.height_scale_interpolation w (shift_box_coordinates e v Z) (shift_box_coordinates e v B') (h_mem_481.1.smooth_curve_pair_function h_ne_zero_128)
    (h_mem_481.1.smooth_curve_pair_function h_loc_3238) hind hT h_le_3649 ((entropy_le_of_observable h_mem_481.1 h_ne_zero_128).trans h_le_2196) ((entropy_le_of_observable h_mem_481.1 h_loc_3238).trans h_le_2196) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.cubic_splitting_bound]) 3)
  refine ⟨?_, hA.2⟩
  rw [(independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) hind).1, smul_metric_cone_box]

end ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFunctions
