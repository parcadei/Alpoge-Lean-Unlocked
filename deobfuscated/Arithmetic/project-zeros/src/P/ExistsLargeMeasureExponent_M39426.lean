module

public import P.LogCardBoxLeSq_M15724

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_large_measure_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
            witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
          ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ sc.T ∧
        isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z)))
          (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨coeff_add_2, hca⟩ := large_scale_uniform_estimate hS (c₁ + 3)
  obtain ⟨valuation_det_le_of_span, hcb⟩ := ResidueDistribution_3.exists_galois_scale_threshold_2 hS (c₁ + 3)
  refine ⟨coeff_add_2 + valuation_det_le_of_span + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ h_loc_10017 h_arg_12993 J σ' hσ1 h_loc_18522
    R hR B' Z h_mem_481
  have h_loc_11813 : coeff_add_2 ≤ c := by omega
  have h_le_7033 : valuation_det_le_of_span ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_1780 : (1 : ℝ) ≤ lo := h_loc_6586.trans h_loc_18522
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with h_arg_3884
  have hε0 : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : siegel_uniformization_1 B' := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Box Q) (Φ := Box N))
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.snd_projection_condition (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, h_loc_2990⟩ := ResidueAverages.order_condition_slice_bound hc1 hC hst h_le_1780 hhi
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have h_le_5243 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h_le_6305 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.hundred_le_Q α
    exact (Real.log_le_log lie_103 ((le_mul_of_one_le_right lie_103.le h_le_6305).trans h1)).trans (hC.pointwise_pos α)
  have h_loc_20310 : ∀ {Γ : Type} (f : Box N → Γ), isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (Z o)) ≤ sc.T := fun f =>
    ResidueMeasure_10.box_observable_entropy_bound w int_109 f adj_101.le (log_card_box_le_sq adj_101.le h_loc_11725 h_le_5243)
  have h_loc_3372 : ∀ {Γ : Type} (f : Box Q → Γ), isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => f (B' o)) ≤ sc.T := fun f =>
    ResidueMeasure_10.box_observable_entropy_bound w hB f adj_101.le (log_card_box_le_sq adj_101.le h_loc_11725 hC.pointwise_pos)
  have hF : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ sc.T := h_loc_3372 (fun x => x)
  have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_loc_15991 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_le_7863 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt first_period_eq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_3767 : 0 ≤ Θ := hm0.trans h_loc_10017
  have h_mem_2233 : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := h_loc_2990 α
      have h2 := h_arg_12993 α
      have h3 := hC.pointwise_pos α
      have exc_100 := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left exc_100.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases h_mem_2233 with h0 | ⟨h_le_5806, -, hM1⟩
    · simp [h0]
    · have h_ne_zero_630 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right h_loc_15991 h_ne_zero_630).trans (Real.mul_self_sqrt first_period_eq).le
      have h_le_1350 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_le_3767 h_le_5806).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 h_le_1350 h_le_3767 first_period_eq, mul_le_mul_of_nonneg_left h_le_1350 h_loc_15991⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ sc.T ∧
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases h_mem_2233 with h0 | ⟨h_le_5806, h_le_4108, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [ResidueMeasure_10.siegel_shift_estimate e (fun α => (J α).toEquivariantApproximation.toInv_100) u Z]
      simp [isi_100, h0]
      linarith
    · have h2 := (hca c h_loc_11813 w sc g h_le_8075 hG e st m l L q₀ N Q H hC J u hu).2.1 Z int_109
      have h3 := (abs_le.mp h2).2
      have h_monic_27 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_loc_10017 first_period_eq
      have hn2 : isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (matrix_norm_nonneg _) adj_101.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 ?_⟩
      · have h_loc_3990 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul h_loc_11725 h_le_4108 hm0 adj_101.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT adj_101.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, h_le_7863]; ring
        rw [e1]
        have h_le_1350 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_le_3767 h_le_5806).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left h_le_1350 first_period_eq
        have spe_100 : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_le_5806)
        linarith
  have h_loc_4254 : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have hme_102 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [h_arg_3884]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one adj_101]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have h_le_3600 : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [h_arg_3884, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos adj_101
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have spe_100 : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have finite_prime_condition_of_max_valuation_diff : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have integral_polynomial_hypothesis_of_aux_conditions : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := h_le_8075.2.2.2.1
    have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have eval_zero_combination_eq_sq : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT adj_101.le).trans (pow_two sc.T).symm.le
    have hlo_139 : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have polynomial_relation_iff : 0 ≤ sc.T ^ 2 := by positivity
    have h_loc_14860 : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul hlo_139 spe_100 (by positivity) polynomial_relation_iff
      rw [finite_prime_condition_of_max_valuation_diff]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 polynomial_relation_iff
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have differential_control_of_integrality : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by linarith
    have field_condition_of_matrix_valuation : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg first_period_eq (sq_nonneg Θ), mul_nonneg h_loc_15991 (sq_nonneg Θ), hF, h_loc_20310, h_loc_3372,
    h_loc_4254, h_le_3600, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, congruent_one_pow⟩
  have hd := (hca c h_loc_11813 w sc g h_le_8075 hG e st m l L q₀ N Q H hC J u hu).1 B' Z h_mem_481
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have h_le_6533 : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_6533]; linarith
  have hIn := hcb c h_le_7033 w sc g h_le_8075 hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := bounded_filtration_fixed_smul _ hσ1 hIn (exi_114 B' Z) h_mem_481
  have h2 : dist (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z))
      (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ σ' * ε := by
    rw [IndependentSumNormalForm.siegel_shift_family_bound, ← MetricCone.smul_metric_cone_box, MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z)))
    (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z))
    (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasure
