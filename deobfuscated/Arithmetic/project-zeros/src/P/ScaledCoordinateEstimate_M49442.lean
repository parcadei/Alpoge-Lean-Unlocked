module

public import P.WeightSequenceData_M83083
public import P.ExistsPowerBetweenBounds_M36801
public import P.DistSumLeSumDist_M16121
public import P.TrivialReductionBound_M96623

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_coordinate_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ δ : ℝ,
    (∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r δ (E.frame_vanishing_and_independence F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : PrimeSumParameters_1 L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.preserves_product_and_polynomial →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.measure_scale_2 i)) →
      E.EncodingSizeBounds m (E.frame_vanishing_and_independence v) q → E.galois_weight_bound_1 m r δ (E.frame_vanishing_and_independence v) → E.RelativeDifferentialPointData m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.arithmetic_measure_constant * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence v) q X) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := ArithmeticResidueChoice.exists_rational_scale_of_exp_bound (L := L)
  obtain ⟨scaled_observable_family, hM⟩ := ArithmeticWeights.encoding_size_bounds_transfer_1 (L := L) k
  refine ⟨max (max cS scaled_observable_family) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' h_loc_15035 h_loc_8337 h_arg_8100 hi h_loc_16077 h_iff_5 h_loc_10208 h_loc_8258 h_le_1673
    h_loc_19048 h_loc_9256 h_loc_23210 h_loc_23479 h_loc_1951 hX => ?_⟩
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have h_loc_16275 := E.log_terms_le_fractional_powers.1.2
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ pol_110) h_loc_16275.2.2.1
  have h_ne_zero_1056 : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one h_le_1699
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.scaled_coordinate_measure σ 0 X = 0 := by simp [BlowupSequenceOpenCover.scaled_coordinate_measure]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [EquivariantResidueModel.exists_fixed_tripotent_of_idempotent, EquivariantResidueModel.b, Place_1.valuation_transform_zero, Place_1.base_value_eq_zero]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_ne_zero_1056 (inv_nonneg.mpr (pow_nonneg h_diff.le k))
    linarith
  obtain ⟨S, hP, h_mem_539, hr, h_mem_1223, h_loc_12415, h_ne_zero_861, h_loc_14512, h_loc_3229, hAU, h_le_2559, h_subset_49, hUle, h_loc_5331, h_arg_1645, htop, h_loc_14638⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 h_loc_15035 h_loc_8337 h_arg_8100
      h_loc_9256.2.2.2.2 h_loc_23479 h_loc_1951
  obtain ⟨Lt, h_le_7039⟩ := NumberFieldDistribution_3.trivial_reduction_bound S h_mem_1223 X hX
  let F : E.WeightSequenceData :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, one_le_m := hm1,
      nat_abs_le_level_bound := hmm', r_le := h_loc_15035, index_le_scale := h_loc_8337, index_le_scale_size := h_arg_8100, relfinrank_and_pow_lt_char := hi, scale_witness := h_loc_16077, sigma_le_beta_mul_z := h_iff_5,
      finite_matrix_identity_3 := h_loc_10208, coeff_eq_zero_of_ge := h_loc_8258, alpha_le_one := h_le_1673, step_eq_zero_or_bounded := h_loc_19048, exists_smul_translate_of_periodic := hP, upsilon_eq := h_mem_539, r_eq := hr,
      exists_uniform_encoding_bounds := ⟨h_loc_9256.1, h_loc_9256.2.1, h_loc_9256.2.2.1, h_loc_9256.2.2.2.1, h_ne_zero_861⟩,
      local_conditions := ⟨h_loc_9256.1, h_loc_9256.2.1, h_loc_9256.2.2.1, h_loc_9256.2.2.2.1, h_loc_14512⟩,
      adm := h_loc_3229, small_range_sequence := hAU, side := h_le_2559, relative_differential_points := h_subset_49, root_submonoid_le := hUle, hundred_le_u_of_scale_separation := h_loc_5331, upsilon_mul_omega_le := h_arg_1645,
      top_le := htop, omega_mul_upsilon_le_exp := h_loc_14638 }
  have h_le_5518 := hF F h_loc_23210
  have h_loc_23015 : siegel_uniformization_1 Lt.indexed_characteristic_locus := (uniform_pair_iff.mp Lt.eventually_norm_sub_fderiv_le_second_variable).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.five_le_of_matrix_bound
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ map_zeta_ratio (by omega)) h
  have h_le_3126 : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans h_loc_16275.2.2.2.1)
  have h_le_468 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ]
  have h_le_1780 : (1 : ℝ) ≤ E.sc.lo := pol_110.trans h_le_3126
  have h_loc_8513 : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [h_le_468]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans h_le_3126)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.lower_scale_sq_le_prime_pow
  have h_le_6670 : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [h_le_468]; exact h_le_1780.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.lower_scale_sq_le_prime_pow)
  have hpr : thi_100 (fun o => E.w.conjugate_integer_family 1 X o ≠ E.w.conjugate_integer_family 1 Lt.indexed_characteristic_locus o) ≤ (E.Υ : ℝ)⁻¹ := by
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_loc_12071 : (q : ℝ) ≤ S.Ω := by exact_mod_cast h_mem_1223
    have h_ne_zero_348 : (0 : ℝ) < S.Ω := lt_of_lt_of_le tan_101 h_loc_12071
    have h_le_8100 : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast h_loc_23479.2.1
    calc thi_100 (fun o => E.w.conjugate_integer_family 1 X o ≠ E.w.conjugate_integer_family 1 Lt.indexed_characteristic_locus o)
        ≤ thi_100 (fun o => ∃ j, (Lt.indexed_characteristic_locus o j).val ≠ (X o j).val) := by
          refine ResidueSums.event_functional_mono fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := h_le_7039
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have h_le_7967 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ h_ne_zero_348 (by positivity)]
          have := mul_le_mul h_loc_8513 (h_le_8100.trans h_loc_12071) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have h_le_7967 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have h_loc_7122 : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have homogeneous_component_mem_move := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.frame_vanishing_and_independence v) σ X Lt.indexed_characteristic_locus
    h_loc_9256 F.local_conditions hX h_loc_23015 (le_trans (by exact_mod_cast h_loc_15035) h_loc_8337) h_loc_16077 h_iff_5 h_loc_10208 hpr
  have h_lt_1098 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_diff.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith [E.number_field_measure_eq]
    nlinarith
  have hab := (abs_le.mp homogeneous_component_mem_move).1
  have h_loc_1851 : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_lt_1098 h_ne_zero_1056
  change E.arithmetic_measure_constant * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence v) S.Ω Lt.indexed_characteristic_locus) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure σ r Lt.indexed_characteristic_locus)) at h_le_5518
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
