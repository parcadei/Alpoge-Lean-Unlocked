module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendsto_normalized_residue_value (E : BlowupSequenceOpenCover L) (y : E.w.W.M.F) : isi_100 (E.S.dist_le_of_rare_residue_error y) = isi_100 y :=
  (com_125.Field.GradedCoefficientSystem.residue_map_preserves_invariants E.S.res y).2

theorem coordinate_extension_uniformization_1 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    [∀ z, NeZero (q z)] {X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)} (h : E.coordinate_extension_condition X) (z : ι) : siegel_uniformization_1 (X z) :=
  (joint_iff_marginals_and_independence.mp h).1 z

theorem card_coordinate_family_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → galois_weight_type L) (q : ι → ℕ) [∀ z, NeZero (q z)]
      (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ z, E.EncodingSizeBounds m (a z) (q z)) →
      E.coordinate_extension_condition X → isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨c, hc⟩ := exists_uniform_index_card_bound (L := L) κ
  refine ⟨c, fun E hE ι _ _ m a q _ X hcard h_loc_15316 hX => ?_⟩
  have h1 := hc E hE m a q X hcard h_loc_15316 (coordinate_extension_uniformization_1 E hX)
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  rw [tendsto_normalized_residue_value]
  have h0 : 0 ≤ isi_100 (E.residue_family_element a q X) := dist_nonneg
  calc isi_100 (E.residue_family_element a q X) ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = E.Z ^ (2 * κ + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ int_109 (by omega)

theorem fiber_lipschitz_sq_le (E : BlowupSequenceOpenCover L) {q : ℕ} [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (hX : siegel_uniformization_1 X)
    (hq : q ≤ E.top) : isi_100 (E.S.ControlledFiberMap X) ^ 2 ≤ E.Z ^ 8 := by
  show isi_100 (E.S.dist_le_of_rare_residue_error (witt_lift_matrix_condition E.w.W X)) ^ 2 ≤ E.Z ^ 8
  rw [tendsto_normalized_residue_value, size_sq_eq_log_card E X hX]
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 1 < E.P)
  have tan_101 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [mem_of_coordinate_extension, ZMod.card]
  set d := Fintype.card E.w.D
  set N := ⌈E.Z ^ 5⌉₊
  have hqt : (q : ℝ) ≤ (E.P : ℝ) ^ N := by
    have : q ≤ E.P ^ N := hq
    exact_mod_cast this
  have hlq : Real.log q ≤ N * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log tan_101 hqt
  have hdP : (d : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_le_110 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1.le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hN : (N : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [hcard, Real.log_pow]
  have h_le_5478 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
  calc (d : ℝ) * Real.log q ≤ d * (N * Real.log E.P) := mul_le_mul_of_nonneg_left hlq has_matrix_derivative_at_ratio
    _ = N * (d * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hN (hdP.trans h_loc_24871) (mul_nonneg has_matrix_derivative_at_ratio h_le_110) (by positivity)
    _ ≤ E.Z ^ 8 := by
        have abv_100 : E.Z ^ 5 + 1 ≤ E.Z ^ 7 := by
          have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
          have h7 : E.Z ^ 7 = E.Z ^ 5 * E.Z ^ 2 := by ring
          have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)]
        calc (E.Z ^ 5 + 1) * E.Z ≤ E.Z ^ 7 * E.Z := mul_le_mul_of_nonneg_right abv_100 (by linarith)
          _ = E.Z ^ 8 := by ring

theorem integral_div_le_interval_count_mul_width (g : FiniteSetWithZeroAndFinset) (a : ℝ → ℝ≥0) (h1 : ∀ μ, a μ ≤ 1)
    (h0 : ∀ μ, (∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) → a μ = 0) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with h_arg_4920
  have hβ := g.beta_condition
  have hB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.inv_sq_pos; positivity))
  have hsupp : ∀ μ, μ ∉ Set.Ioc g.β B → a μ = 0 := by
    intro μ hμ
    apply h0
    intro i hi hmem
    apply hμ
    obtain ⟨hl, hr⟩ := hmem
    refine ⟨lt_of_le_of_lt ?_ hl, le_trans hr ?_⟩
    · exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.inv_sq_pos; positivity))
    · apply mul_le_mul_of_nonneg_left _ hβ.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ g.inv_sq_pos.le
      exact_mod_cast hi
  have hg : Integrable ((Set.Ioc g.β B).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β B) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_) hg
          (Filter.Eventually.of_forall fun μ => ?_)
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · exact div_nonneg (by positivity) (by linarith [hμ.1])
          · simp [hsupp μ hμ]
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · rw [Set.indicator_of_mem hμ]
            show (a μ : ℝ) / μ ≤ μ⁻¹
            rw [div_eq_mul_inv]
            have : 0 < μ := by linarith [hμ.1]
            calc (a μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast h1 μ) (by positivity)
              _ = μ⁻¹ := one_mul _
          · simp [hsupp μ hμ, hμ]
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Set.Ioc g.β B ⊆ Set.Ioi (0 : ℝ) from fun μ hμ => lt_trans hβ hμ.1)]
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hB)]
    _ = g.K * g.η := by
        rw [show B / g.β = Real.exp (g.K * g.η) by rw [h_arg_4920]; field_simp, Real.log_exp]

theorem card_automorphisms_le_weight (E : BlowupSequenceOpenCover L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h2 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ E.P)) _
  exact h2.trans (h3.trans E.pow_le)

theorem galois_weight_le_fourth_pow (E : BlowupSequenceOpenCover L) {m : ℕ} {f : PolynomialListBounds L} (hf : ∀ τ j, f τ j ≤ m) (hm : (m : ℝ) ≤ E.Z) :
    galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem f) ≤ E.Z ^ 4 := by
  have hon := NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_12435 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have h1 := E.exp_le_pow_mul_exp
    have h2 := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith
  have h_loc_13532 : ∀ τ, weight_family_integral m (E.exists_multiple_of_eigenvalue_mem f τ) ≤ m * E.Z := by
    intro τ
    obtain ⟨-, hT, h1⟩ := hon τ
    unfold weight_family_integral
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (E.exists_multiple_of_eigenvalue_mem f τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, E.Z :=
          Finset.sum_le_sum fun k _ => (integral_div_le_interval_count_mul_width E.g (E.exists_multiple_of_eigenvalue_mem f τ k) (h1 k) (hT.2 k)).trans h_loc_12435
      _ = m * E.Z := by simp
  have hd := card_automorphisms_le_weight E
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold galois_weight_bound_2
  calc ∑ τ, weight_family_integral m (E.exists_multiple_of_eigenvalue_mem f τ) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (m : ℝ) * E.Z :=
        Finset.sum_le_sum fun τ _ => h_loc_13532 τ
    _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (m * E.Z) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_right hm (by linarith)) (by positivity) (by linarith)
    _ = E.Z ^ 3 := by ring
    _ ≤ E.Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticFieldMeasure

end
