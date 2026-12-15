module

public import P.ScaledCoordinateMeasure_M95856
public import P.UniformizationOfBasisImages_M24480
public import P.UniformSingleCoordinate_M44247
public import P.PowerBasisBoundedProduct_M31659
public import P.FinsetSumMemCone_M52545
public import P.FrameMatrixMulApplyMono_M48652
public import P.ValuationMatrixLeSqrt_M33990
public import P.CoordinateMeasureEquivariant_M18102
public import P.NormFinsetSumLe_M33164
public import P.DistFixedTripotentLe_M14136
public import P.IntegralBoundLeOne_M09622
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticWeights
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sum_le_sum_dist_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact key _

theorem row_and_column_sum_bounds {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem norm_scaled_coordinate_measure (E : BlowupSequenceOpenCover L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension E.w.D q} (hX : siegel_uniformization_1 X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : SmallRangeSequence E.w E.sc m q) :
    isi_100 (E.scaled_coordinate_measure σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold BlowupSequenceOpenCover.scaled_coordinate_measure
  refine (com_125.Field.Quantitative_1.GaloisSubgroups_1.norm_finset_sum_le_1 E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, isi_100 ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [Ari_102.MetricCone.gauss_valuation_smul]
    exact mul_le_mul_of_nonneg_left (com_125.Field.Quantitative_1.GaloisExtension_5.valuation_matrix_le_sqrt E.w hX
      (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (row_and_column_sum_bounds hσ hr) (Real.sqrt_nonneg _)

theorem witt_antitone_weight_estimate (E : BlowupSequenceOpenCover L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : characteristic_locus → mem_of_coordinate_extension E.w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension E.w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : thi_100 (fun o => E.w.conjugate_integer_family 1 X o ≠ E.w.conjugate_integer_family 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.scaled_coordinate_measure σ r X) (E.scaled_coordinate_measure σ r X') ≤ σ 0 * (2 * exists_uniform_approximation_exponent x F) := by
  unfold BlowupSequenceOpenCover.scaled_coordinate_measure
  refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * exists_uniform_approximation_exponent x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [Ari_102.MetricCone.dist_smul_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.card_coordinate_extension_1]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine dist_le_of_rare_disagreement_1 E.w.W
      (hX.1.comp (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x)))
      (hX'.1.comp (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x))) ?_ hx2 hc
    refine le_trans (com_125.frame_matrix_mul_apply_mono (B := fun o => E.w.conjugate_integer_family 1 X o ≠ E.w.conjugate_integer_family 1 X' o) fun o h he => h ?_) hx
    show basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (E.w.conjugate_integer_family 1 X o) = basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (E.w.conjugate_integer_family 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * exists_uniform_approximation_exponent x F := by unfold exists_uniform_approximation_exponent; positivity
  exact mul_le_mul_of_nonneg_right (row_and_column_sum_bounds hσ hr) h0

theorem encoding_size_bounds_transfer_1 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : galois_weight_type L) (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q)
      (X' : characteristic_locus → mem_of_coordinate_extension E.w.D q'), E.EncodingSizeBounds m a q → E.EncodingSizeBounds m a q' → siegel_uniformization_1 X → siegel_uniformization_1 X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      thi_100 (fun o => E.w.conjugate_integer_family 1 X o ≠ E.w.conjugate_integer_family 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.pow_100 a q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) - E.S.b (E.ℛ.pow_100 a q' X') (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.power_basis_bounded_product (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' h_loc_15316 h_loc_4263 hX hX' h_linIndep_34 hσ h_loc_8049 h_loc_23419 hpr
  have hc : k + 40 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have adj_101 : 0 < E.sc.T := by linarith
  have pol_110 : 1 ≤ E.sc.T := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ map_zeta_ratio (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have h_le_6929 : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, h_mem_1684⟩, hW⟩, _⟩ := E.log_terms_le_fractional_powers
  obtain ⟨_, _, h_loc_22088, h_le_6179, _⟩ := hW
  have h_le_1699 : 1 ≤ E.g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h_loc_8098 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have dedekind_valuation : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ h_loc_8098 (by omega)
  have double_le_scaled_pow : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real :=
    (pow_le_pow_right₀ pol_110 (by omega : 40 ≤ E.nat_matrix_to_real)).trans (pow_le_pow_left₀ adj_101.le (by nlinarith) _)
  have h_le_1017 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := one_le_pow₀ h_loc_8098
    have h2 := E.lower_scale_sq_le_prime_pow
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ, BlowupSequenceOpenCover.P]
    have h4 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real * (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul h_le_6179 h_le_6179 (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have h_le_7648 : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have h_loc_10551 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) h_le_7648
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have h_loc_8371 : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (double_le_scaled_pow.trans h_le_1017)
  have h_loc_7122 : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have h_le_8080 : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have hlo_139 : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ pol_110 (by norm_num : 40 ≠ 0)
      linarith
    refine h_loc_8371.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlo_139
  have h_le_6533 : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [h_loc_23419 r le_rfl] at this
    exact this
  have h_le_681 : σ 0 ≤ E.g.β * E.Z := h_loc_8049 0
  have h_loc_14658 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have hy : dist (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.uniform_coordinate_extension_estimate (by omega) h_loc_14658 h_loc_15316.2.2.2.2 h_loc_4263.2.2.2.2 hX hX' (hpr.trans h_loc_10551)
  have hy2 : dist (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', h_arg_5656, h_arg_13252⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' h_loc_4263 hX'
  have h_le_1002 : isi_100 z' ≤ Real.sqrt E.sc.T :=
    AverageEstimates.height_le_of_filtration E.w.W.mass (Real.sqrt_nonneg _) h_arg_5656
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq adj_101.le
  have h_le_5702 : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ pol_110
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := pol_110
  have h_le_1447 : isi_100 (E.ℛ.pow_100 a q' X') ≤ 2 * E.sc.T := by
    have h1 : isi_100 (E.ℛ.pow_100 a q' X') ≤ dist (E.ℛ.pow_100 a q' X') z' + isi_100 z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have form_nonneg_of_mem : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) = 0 := com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension _
  have h_loc_4055 : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X')) = 0 := com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension _
  have hL := E.S.exists_alg_closed_valuation_extension.boundary_difference_distance_bound (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') form_nonneg_of_mem
  have hR := E.S.exists_alg_closed_valuation_extension.lipschitz_difference_bound (E.ℛ.pow_100 a q' X') form_nonneg_of_mem h_loc_4055
  have h_le_1971 : dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value _)) ?_
    refine (Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _).trans ((norm_scaled_coordinate_measure E hX hσ h_loc_23419 h_loc_15316.2.2.2.2).trans ?_)
    exact mul_le_mul h_le_681 hsq (Real.sqrt_nonneg _) (by positivity)
  have h_le_110 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff
      _ ≤ E.Z := by linarith
  have hle_124 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul h_linIndep_34 h_le_110 hle_124 h_diff.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul h_le_6929 h_le_6929 h_diff.le adj_101.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hf := com_125.Field.Quantitative_1.GaloisExtensions_1.approximation_error_le_inv_pow_1 hT h_loc_7122 h_loc_8371
  have hdn : dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (com_125.Field.Quantitative_1.GaloisNumberField.dist_fixed_tripotent_le E.S.exists_alg_closed_valuation_extension _ _).trans
      ((witt_antitone_weight_estimate E hX hX' hσ h_loc_23419 hpr h_le_8080 hF).trans ?_)
    have h0 : 0 ≤ 2 * exists_uniform_approximation_exponent (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold exists_uniform_approximation_exponent; positivity
    calc σ 0 * (2 * exists_uniform_approximation_exponent (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul h_le_681 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have h_ne_zero_861 : 0 < E.Z ^ (k + 1) := by positivity
  have h_mem_405 : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have integral_base_eq : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.nat_matrix_to_real := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
    have abv_100 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left h_mem_405 (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := abv_100
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := h5
  have h_ne_zero_1243 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have h_loc_9582 : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ pol_110 (by norm_num)
    have abv_100 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left h_mem_405 (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := abv_100
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have exists_root_action_scalar : 2 * dist (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o
        ≤ 2 * ((E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) integral_base_eq) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have grading_compatibility_of_conjugation : 2 * isi_100 (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * isi_100 (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h_ne_zero_1243) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.pow_100 a q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) - E.S.b (E.ℛ.pow_100 a q' X') (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X'))|
      ≤ |E.S.b (E.ℛ.pow_100 a q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) - E.S.b (E.ℛ.pow_100 a q' X') (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X))| +
        |E.S.b (E.ℛ.pow_100 a q' X') (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) - E.S.b (E.ℛ.pow_100 a q' X') (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.pow_100 a q X) (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) ProjectiveKobayashiChain.o +
        2 * isi_100 (E.ℛ.pow_100 a q' X') * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add exists_root_action_scalar grading_compatibility_of_conjugation
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticWeights

end
