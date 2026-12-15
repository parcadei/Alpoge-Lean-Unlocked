module

public import P.ExistsResidueSpecialization_M80458
public import P.UniformizationOfEncodingBounds_M69489
public import P.PowerBasisBoundedProduct_M31659
public import P.IndepPolarConeEstimate_M69626
public import P.QuadruplePairOfBounded_M86660
public import P.PairingActionInvariant_M21962
public import P.FinitePolynomialSystemEstimate_M26091
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.AdelicMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniformization_of_encoding_bounds (E : BlowupSequenceOpenCover L) {m q : ℕ} {a : galois_weight_type L} (h : E.EncodingSizeBounds m a q) :
    SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩

theorem paired_bounds_mem (E : BlowupSequenceOpenCover L) {m q : ℕ} [NeZero q] {a : galois_weight_type L} {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
    (h : E.EncodingSizeBounds m a q) (hX : siegel_uniformization_1 X) : (E.ℛ.pow_100 a q X, E.ℛ.pow_100 a q X) ∈ finite_ball_pairs E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem smul_pair_mem (E : BlowupSequenceOpenCover L) (g : configuration_permutation_subgroup prime_measure_index) (y u : E.w.W.M.F) (h : (y, u) ∈ finite_ball_pairs E.ℛ E.g) :
    (g • y, g • u) ∈ finite_ball_pairs E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.pow_100 a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.pow_100 a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', prime_power_lift_condition_reindex g X, h1, h2, ha, ha', hadm, hX.prime_power_lift_condition_reindex g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha'⟩ hadm g X hX]

theorem exists_annihilator_mod_principal : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) {Γ : Type} [Fintype Γ] (T' : characteristic_locus → Γ)
      (z v : E.w.W.M.F), E.EncodingSizeBounds m a q → siegel_uniformization_1 (fun ω => (X ω, T' ω)) → bou_100 T' z → bou_100 T' v → E.ultrafilter_bounded z →
      E.ultrafilter_bounded v → matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X ⊞₂ z)) (E.S.dist_le_of_rare_residue_error v) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error z) (E.S.dist_le_of_rare_residue_error v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v h_loc_15316 hU hz wed_100 hzt hvt => ?_⟩
  obtain ⟨-, hme_102, h_loc_1431⟩ := hE
  have hX : siegel_uniformization_1 X := (show siegel_uniformization_1 (exi_114 X T') from hU).exists_level_three_translate
  have hfix : bou_100 X (E.ℛ.pow_100 a q X) := E.ℛ.fix X (uniformization_of_encoding_bounds E h_loc_15316) h_loc_15316.2.2.2.2 hX
  have hap : quadruple_pair_condition E.w.toExt {E.ℛ.pow_100 a q X} {z, v} := by
    refine ExtendedRiemannHypothesis_1.EquivariantResidueModel.quadruple_pair_of_bounded (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact wed_100
  have h_loc_3471 := E.indep.strip _ _ (paired_bounds_mem E h_loc_15316 hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_lt_1098 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h_le_6517 : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have pol_110 : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact hme_102
  have h_le_8034 : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have h_loc_18580 : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    h_loc_1431.trans (inv_anti₀ h_loc_18580 (le_self_pow₀ h_le_8034 (by omega)))
  have h_ne_zero_192 : E.sc.T ≠ 0 := h_loc_18580.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_2751 : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) h_lt_1098.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ h_lt_1098 h_loc_2751
  linarith

theorem exists_flat_measure_of_even_prime_power (k κ : ℕ) {Z s γ : ℝ} (int_109 : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (h_ne_zero_669 : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have map_zeta_ratio : (1 : ℝ) ≤ Z := by linarith
  have h_diff : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ map_zeta_ratio
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ map_zeta_ratio
  have h_ne_zero_861 : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ map_zeta_ratio)
  have h_ne_zero_1119 : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have h_mem_481 : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right h_mem_481 (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := h_ne_zero_1119
  have h_le_8175 : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ map_zeta_ratio (by norm_num)
    nlinarith
  have h_le_4269 : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) h_diff.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right h_le_8175 h_le_4269
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := h_ne_zero_1119
  have h_le_3083 : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le map_zeta_ratio hB1
  have h_le_1233 : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left h_le_3083 (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [h_loc_22791]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← h_loc_22791] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have lie_103 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have h_le_7942 : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) h_le_7942 (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left map_zeta_ratio (show 0 ≤ M * B by nlinarith)]
    linarith
  · have h_le_6327 : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg h_ne_zero_861.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos h_ne_zero_861 (by positivity)) h_le_6327
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left h_le_6327 hinv
    have exc_101 : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM exc_101.le, mul_le_mul_of_nonneg_right hM1 exc_101.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have h_loc_19305 : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) exc_101.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt h_loc_19305
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have hlo_139 : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := hlo_139
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem encoding_size_estimate : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) {Γ : Type} [Fintype Γ] (T' : characteristic_locus → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.EncodingSizeBounds m a q → siegel_uniformization_1 (fun ω => (X ω, T' ω)) → bou_100 T' z → bou_100 T' v →
      z.mul_volume_ball_le_lintegral_of_circle_average = 0 → isi_100 z ≤ E.Z ^ κ → BoundedProductRing E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X ⊞₂ z)) v ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error z) v + isi_100 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := power_basis_bounded_product (L := L)
  obtain ⟨c₂, hc₂⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v h_loc_15316 hU hz wed_100 h_loc_8439 hme_111 h_mem_1236 => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  obtain ⟨-, hme_102, h_loc_1431⟩ := hE
  have hX : siegel_uniformization_1 X := (show siegel_uniformization_1 (exi_114 X T') from hU).exists_level_three_translate
  have global_bound_of_local_estimates := uniformization_of_encoding_bounds E h_loc_15316
  have hfix : bou_100 X (E.ℛ.pow_100 a q X) := E.ℛ.fix X global_bound_of_local_estimates h_loc_15316.2.2.2.2 hX
  have h_le_2894 : mem_polar_cone_1 (E.ℛ.pow_100 a q X) := E.ℛ.preserved_under_nonneg_shift X global_bound_of_local_estimates h_loc_15316.2.2.2.2 hX
  have h_le_1430 := hc₁ E h_loc_9427 m q a X h_loc_15316 hX
  have h_le_8775 := hc₂ E h_loc_11752 m q a X h_loc_15316 hX
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_loc_2109 : 0 ≤ isi_100 (E.ℛ.pow_100 a q X) := dist_nonneg
  have hny : isi_100 (E.ℛ.pow_100 a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (by omega)).trans hme_102
  have pol_110 : 1 ≤ E.sc.T := (one_le_pow₀ map_zeta_ratio).trans hT
  have h_loc_18580 : 0 < E.sc.T := by linarith
  have h_ne_zero_192 : E.sc.T ≠ 0 := h_loc_18580.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt h_loc_18580.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact h_loc_1431.trans (inv_anti₀ h_loc_18580 (le_self_pow₀ pol_110 (by omega)))
  obtain ⟨N, hN1, h_loc_2028, h_loc_7281, h_arg_953, hlo_101⟩ := exists_flat_measure_of_even_prime_power k κ int_109 hs E.gamma_pos_1.le hγ
  rw [hss] at h_loc_2028 hlo_101
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at hlo_101
  have h_le_7697 : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 h_loc_18580.le)
  have h_le_8437 : 0 ≤ γ' := by rw [hγ']; linarith [E.gamma_pos_1]
  have hS' : Indep E.S (finite_ball_pairs E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    ExtendedRiemannHypothesis_1.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) lie_103) h_loc_18580)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.gamma_pos_1]
  have h_loc_23783 : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) lie_103)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have h_loc_11755 : BoundedProductRing E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.pow_100 a q X) := by
    obtain ⟨y', h1, h2⟩ := h_le_1430
    refine ⟨y', h1.mono ?_, h2.trans (h_loc_23783.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have h_loc_1123 : BoundedProductRing E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := h_mem_1236
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) h_arg_953), h2.trans ho⟩
  have h_loc_15467 : 2 * (N : ℝ) * (isi_100 (E.ℛ.pow_100 a q X) + isi_100 z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (isi_100 (E.ℛ.pow_100 a q X) + isi_100 z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_loc_3471 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.indep_polar_cone_estimate E.S hS' (smul_pair_mem E) (paired_bounds_mem E h_loc_15316 hX) h_le_2894
    (T := X) (T' := T') hU hfix hz h_loc_8439 v wed_100 N hN1 h_le_8437 h_loc_15467 h_loc_11755 h_loc_1123
  have height_cons_one_le_sum : 0 ≤ isi_100 v := dist_nonneg
  have polynomial_descent_of_dehomogenization : isi_100 (E.ℛ.pow_100 a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have h_loc_12056 : isi_100 (E.ℛ.pow_100 a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h_loc_12056 height_cons_one_le_sum]

end ExtendedRiemannHypothesis_1.AdelicMeasure

end

