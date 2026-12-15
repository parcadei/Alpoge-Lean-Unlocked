module

public import P.ExistsIterateCloseToConstant_M86898
public import P.UniformizationExtendCoordinate_M20626
public import P.DifferentBound_M83818
public import P.ExistsUniformArithmeticBound_M61526
public import P.CardSqLeScale_M17171
public import P.EventuallyPlaneIntegralEstimate_M16493
public import P.FiniteUnionLeSum_M19182
public import P.NonnegOfInvariantApproximation_M68529

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open FinitePlaceMeasure in
theorem iterate_approximation_error_le (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (F : E.WeightSequenceData) (k : ℕ),
    k < F.r → dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • exists_iterate_close_to_constant F (k + 1))) (E.S.exists_fixed_tripotent_of_idempotent (E.A • exists_iterate_close_to_constant F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.GaloisAction.equivariant_residue_model_condition hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have h_le_3296 : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have hn : (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n = F.m' := ExtendedRiemannHypothesis_1.RationalUltrascale.depth_index hm1 F.index_le_scale_size
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have h_le_4131 : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_4131
  have h_loc_16275 := E.log_terms_le_fractional_powers.2.1
  have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := h_loc_16275.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := h_loc_16275.2.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
  have h_loc_15369 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_le_3065 : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_2083 (by omega)).trans hlo
  have hle_130 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_2083 (by omega)).trans hlo
  have h_le_3419 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_2083 (by omega)).trans hlo
  have h_le_1780 : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ h_mem_2083).trans h_le_3065
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_le_8717 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_1780 (by norm_num)).trans h_le_468
  have h_le_3490 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) c₀).trans hle_130).trans h_le_8717
  have h_mem_1528 : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.sum_fiber_eq_sum_sigma
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.exists_computable_growth_exponent P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := card_sq_le_scale E
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_loc_3635 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.preserves_product_and_polynomial := by exact_mod_cast E.first_index_le
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.relation_term_weight, E.canonical_order_change_frame]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.inv_sq_pos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_le_pow_mul_exp
  have h_le_7061 : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := h_loc_3635.trans hZT
  have hSP : F.S.P = E.P := F.exists_smul_translate_of_periodic
  have h_loc_15795 : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.level_eq_mul_next k h_le_3296, hSP, F.upsilon_eq]; push_cast [BlowupSequenceOpenCover.Υ]; ring
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.index_le_scale
  have h_le_3102 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have h_loc_23581 : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  have h_loc_11507 : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_le_6649 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_loc_25005 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [h_le_3102, h_loc_11507, h_loc_23581, h_le_4131, h_le_6649]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd h_le_3102 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (h_loc_11507.trans h_loc_23581).trans h_le_4131
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.beta_condition (by linarith)).le
  have h_loc_14487 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
  have h_le_2922 : ∀ (q : ℕ) [NeZero q], (Fintype.card (mem_of_coordinate_extension E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_loc_14487, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_le_5321 : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [h_loc_14487]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have h_le_7842 : (Fintype.card (weight_stage F k) : ℝ) ≤ Real.exp E.sc.T := card_weight_indices_le_exp F hk h_le_4131
  have h_loc_19637 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (Alg_100 F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (Alg_100 F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (indicator_index_le_rank F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left hle_130 (pow_nonneg h_mem_1528 _)).trans ha.1, ha.2⟩
  have h_le_796 : (Alg_100 F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [h_loc_15795]
    have lie_103 : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have h_loc_17197 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := h_le_3490.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left h_loc_17197 lie_103
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have h_ne_85 : 1 ≤ E.w.extension_set_of_finset := by linarith [E.w.radial_contraction.hundred]
  have h_le_8664 : E.w.extension_set_of_finset ^ 3 ≤ E.Z := (pow_le_pow_right₀ h_ne_85 (by norm_num)).trans E.extension_set_le
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have h_loc_14286 : 4 * (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd h_le_8664 (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul h_loc_15369 (h_le_3065.trans h_le_8717) (by positivity) (by linarith [E.sc.tau_pos])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_1699)
      have abv_100 : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, abv_100, h5, h2]
    rw [h_loc_15795, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.extension_set_of_finset ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right h_loc_14286 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have h_loc_1905 := uniformization_extend_coordinate F hk
  have h_loc_3096 : siegel_uniformization_1 (F.X.X k) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_1905
  have val_151 : k + 1 ≤ F.S.r := by omega
  have h_loc_1974 : siegel_uniformization_1 (F.X.X' k) :=
    (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (F.X.uniformization_of_basis_images (k + 1) val_151))).1 ⟨k, by omega⟩
  have hNames := uniformization_pair_of_ne_1 F hk
  have h_loc_9624 : ∀ γ, siegel_uniformization_1 (weight_sequence_coordinate F k γ) := fun γ => (joint_iff_marginals_and_independence.1 hNames).1 γ
  have h_loc_6230 : ∀ α, siegel_uniformization_1 (integer_constraint_entry F k (localized_indicator_weight_sub_eq k F.S.r α)) := by
    rintro (_ | γ)
    · show siegel_uniformization_1 (integer_constraint_entry F k k); rw [constraint_entry_diag]; exact h_loc_3096
    · exact h_loc_9624 γ
  have h_loc_16567 : ∀ α, siegel_uniformization_1 (integer_constraint_entry F (k + 1) (localized_indicator_weight_sub_eq k F.S.r α)) := by
    rintro (_ | γ)
    · show siegel_uniformization_1 (integer_constraint_entry F (k + 1) k); rw [constraint_entry_succ]; exact h_loc_1974
    · rw [constraint_entry_stable]; exact h_loc_9624 γ
  have h_loc_14658 : ∀ j, ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, weight_sequence_power_series_condition F j⟩
  have trace_bound_of_entry_bounds : ∀ transfer_of_algebraic_independent_images, (transfer_of_algebraic_independent_images = k ∨ transfer_of_algebraic_independent_images = k + 1) → (∀ α, siegel_uniformization_1 (integer_constraint_entry F transfer_of_algebraic_independent_images (localized_indicator_weight_sub_eq k F.S.r α))) →
      E.w.galois_approximation_condition (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m') (optional_place_transition F k) (fun α => E.w.conjugate_integer_family 1 (integer_constraint_entry F transfer_of_algebraic_independent_images (localized_indicator_weight_sub_eq k F.S.r α))) (exists_iterate_close_to_constant F transfer_of_algebraic_independent_images) := by
    intro transfer_of_algebraic_independent_images h_le_515 hU
    have h := E.ℛ.parameter_estimate F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (localized_indicator_weight_sub_eq k F.S.r α))
      (fun α => F.S.N (localized_indicator_weight_sub_eq k F.S.r α)) (fun α => integer_constraint_entry F transfer_of_algebraic_independent_images (localized_indicator_weight_sub_eq k F.S.r α)) (fun _ => 1) h_loc_25005
      (fun α => h_loc_14658 _) (fun α => F.adm _ (indicator_index_le_rank F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [different_bound F hk h_le_515]
    exact h
  have hx1 := trace_bound_of_entry_bounds (k + 1) (Or.inr rfl) h_loc_16567
  have hx0 := trace_bound_of_entry_bounds k (Or.inl rfl) h_loc_6230
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.conjugate_integer_family 1 (integer_constraint_entry F (k + 1) (localized_indicator_weight_sub_eq k F.S.r α))) =
      fun α => α.elim (E.w.conjugate_integer_family 1 (F.X.X' k)) fun γ => E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.conjugate_integer_family 1 (integer_constraint_entry F (k + 1) k) = E.w.conjugate_integer_family 1 (F.X.X' k)
      rw [constraint_entry_succ]
    · show E.w.conjugate_integer_family 1 (integer_constraint_entry F (k + 1) (localized_indicator_weight_sub_eq k F.S.r (some γ))) = E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k γ)
      rw [constraint_entry_stable]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.conjugate_integer_family 1 (integer_constraint_entry F k (localized_indicator_weight_sub_eq k F.S.r α))) =
      fun α => α.elim (E.w.conjugate_integer_family 1 (F.X.X k)) fun γ => E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.conjugate_integer_family 1 (integer_constraint_entry F k k) = E.w.conjugate_integer_family 1 (F.X.X k)
      rw [constraint_entry_diag]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have local_galois_condition : ∀ P ∈ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').ω.S, ∃ h_loc_18442 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → characteristic_locus →
      ZMod ((P : ℕ) ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n),
      E.w.prime_power_approximation_1 P (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n ((ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').τ / 4) h_loc_18442 (fun γ => E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.GermExpressionBound := E.log_terms_le_fractional_powers.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set matrix_radius_condition : ℝ := E.g.β * E.sc.T with h_arg_4920
    have hB : 100 ≤ matrix_radius_condition := by
      rw [h_arg_4920]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right h_le_1699 (by linarith))
    have submodule_independence : (10000 : ℝ) ≤ matrix_radius_condition ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ matrix_radius_condition * matrix_radius_condition := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = matrix_radius_condition ^ 2 := by ring
    set M : ℕ := ⌊matrix_radius_condition ^ 2⌋₊ with h_arg_5284
    have hM1 : matrix_radius_condition ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ matrix_radius_condition ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_lt_1269 : (0 : ℝ) < M := by linarith
    have h_lt_375 : 0 < M := by exact_mod_cast h_lt_1269
    have h_loc_19448 : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.exists_computable_growth_exponent P hP).2
    have h_mem_1963 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨h_loc_18442, h_loc_13119⟩ := E.w.large_modulus_coordinate_estimate hPs (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n (q := Alg_100 F k)
      ((P : ℕ) ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ h_lt_375)
      (fun γ => by
        have h₁ := (F.adm _ (indicator_index_le_rank F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _) (hM2.trans h_le_3419) h_lt_1269.le
            (pow_nonneg h_mem_1528 _)
        have h₃ : ((((P : ℕ) ^ (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (Alg_100 F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (weight_sequence_coordinate F k) hNames
    refine ⟨h_loc_18442, h_loc_13119.1, fun α τ' => (h_loc_13119.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ h_mem_1963.ne',
      div_le_div_iff₀ h_lt_1269 (by norm_num)]
    have h_ne_zero_1056 : 0 < E.g.β := by linarith
    have hlo_102 : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (matrix_radius_condition ^ 2 / 2) := by
      have : E.g.β⁻¹ * (matrix_radius_condition ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [h_arg_4920]; field_simp
      rw [this]
      have shifted_commutator_sandwich_eq_zero : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have mul_106 : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) h_le_1699
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (matrix_radius_condition ^ 2 / 2) := hlo_102
      _ ≤ E.sc.τ * M := mul_le_mul h_loc_15369 (by linarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_1056])
  let integer_index_set : com_125.Field.Quantitative_1.NumberFieldScaleData E.w (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (weight_stage F k)
      (mem_of_coordinate_extension E.w.D (F.S.N (k + 1))) (F.S.N k) (Alg_100 F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := optional_place_transition F k
      concatenate_intervals := fun t => by rw [hn]; exact (weight_sequence_power_series_condition F _ t.2).1
      scaled_pair_bound := fun t => (weight_sequence_power_series_condition F _ t.2).2.1
      le_one := fun t => (weight_sequence_power_series_condition F _ t.2).2.2
      fin_100 := E.g.β * E.Z
      beta_le_mul := le_mul_of_one_le_right (by linarith) map_zeta_ratio
      le_scaled_bound := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => error_successor_interlacing F k m μ
      field_tower_derivation_property_of_uniformity := fun m μ h => by
        have := scaled_weight_difference_bounds F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => weight_exponent_eq_of_ne F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      mem_family := h_le_7842
      local_condition_1 := h_le_5321
      eventually_norm_sub_fderiv_le_second_variable := h_loc_1905
      U := weight_sequence_coordinate F k
      uniform_comparison := h_loc_9624
      initial_bound_eq := fun a => by
        rcases a with i | i
        · rw [weight_sequence_coordinate_inl_left]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [weight_sequence_coordinate_inl_inr]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      random_variable_refl := fun b => by
        obtain ⟨⟩ := b
        rw [weight_sequence_coordinate_inr]
        exact FiniteMeasureModels.random_variable_relation_refl _
      uniform_power_bounds := h_loc_19637
      local_galois_condition := local_galois_condition
      index_bounds := h_le_796 }
  have hw := weight_sequence_bounds F hZT
  have h_loc_17340 : integer_index_set.NumberFieldApproximationData (E.measure_scale_2 F.i) (witt_root_weight E F.i) := fun m μ h => by
    have := scaled_weight_difference_bounds F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact com_125.Field.prime_mem_ker _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact h_le_7061
    linarith
  have hlo_200 : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have h_loc_6666 : Loc (E.w.conjugate_integer_family 1 (F.X.X' k)) := Loc.comp h_loc_1974.1 (fun z : mem_of_coordinate_extension E.w.D (F.S.N k) => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) z)
  have h_loc_2827 : Loc (E.w.conjugate_integer_family 1 (F.X.X k)) := Loc.comp h_loc_3096.1 (fun z : mem_of_coordinate_extension E.w.D (F.S.N k) => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) z)
  have hp1 : thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X' k) o ≠
      E.w.conjugate_integer_family 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [weight_sequence_coordinate_inr]; exact exists_uniform_arithmetic_bound F hk h4
  have hp0 : thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X k) o ≠
      E.w.conjugate_integer_family 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X k) o ≠
        E.w.conjugate_integer_family 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.conjugate_integer_family 1 (weight_sequence_coordinate F k (.inr ())) o) = 0 := by simp [thi_100]
    rw [this]; linarith [E.sc.tau_pos]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (ExtendedRiemannHypothesis_1.RationalUltrascale.depth E.sc F.m') E.g (com_125.Field.Quantitative_1.FlatUltrafilterModel.ball_scale_condition.mono E.w (by omega) E.log_terms_le_fractional_powers) h_le_7061
    (Spec k F.S.r) Unit (weight_stage F k) (mem_of_coordinate_extension E.w.D (F.S.N (k + 1))) (F.S.N k) (Alg_100 F k) integer_index_set
    (E.measure_scale_2 F.i) (witt_root_weight E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h_loc_17340
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl hlo_200 (E.w.conjugate_integer_family 1 (F.X.X' k)) (E.w.conjugate_integer_family 1 (F.X.X k)) h_loc_6666 h_loc_2827 hp1 hp0
    (exists_iterate_close_to_constant F (k + 1)) (exists_iterate_close_to_constant F k) hx1 hx0

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily

end
