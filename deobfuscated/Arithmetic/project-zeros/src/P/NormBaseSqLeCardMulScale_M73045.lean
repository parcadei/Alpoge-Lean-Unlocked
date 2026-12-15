module

public import P.WeightSequenceData_M83083
public import P.IterateApproximationErrorLe_M59382
public import P.InitialIteratePairing_M89842
public import P.BilinearFormLowerBound_M42036
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem WeightSequenceData.norm_base_sq_le_card_mul_scale {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (hc : 2 ≤ E.nat_matrix_to_real) :
    isi_100 F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have h_loc_15316 := F.exists_uniform_encoding_bounds
  have hU := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have h3 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right hU)
  have hX : siegel_uniformization_1 (F.X.X 0) := (joint_iff_marginals_and_independence.1 h3).1 ⟨0, by omega⟩
  exact EquivariantArithmeticFamily.power_basis_different_norm_bound E.ℛ (by omega) hc
    ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩ h_loc_15316.2.2.2.2 hX

theorem gamma_le_pairing_add_error (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.u) := by
  intro k
  obtain ⟨c₁, exists_square_parameter_configuration⟩ := PlaceFamily.iterate_approximation_error_le hH
  obtain ⟨c₂, h_loc_4271⟩ := PlaceFamily.initial_iterate_pairing hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have number_field_polynomial_4 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have double_block_equiv_1 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have specialize_rename_eq_aeval : E.AffineRelationSystem (2 * k + 8) := hE.mono (le_max_right _ _)
  have h_le_5451 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have h_le_5885 : E.Z ^ (2 * k + 8) ≤ E.sc.T := specialize_rename_eq_aeval.2.1
  have adj_101 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) h_le_5885
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F n)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F (n + 1))) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0))
          ≤ dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F (n + 1))) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F n)) +
            dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F n)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (exists_square_parameter_configuration E number_field_polynomial_4 F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [PlaceFamily.terminal_iterate_eq]
  have hvol : ∀ y, E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent y) = 0 := fun y => (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties y y).2.1
  have hlip : |E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F F.r)) - E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0))| ≤
      2 * isi_100 F.B * dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F F.r)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0)) :=
    E.S.exists_alg_closed_valuation_extension.lipschitz_difference_bound F.B (hvol (E.A • PlaceFamily.exists_iterate_close_to_constant F F.r)) (hvol (E.A • PlaceFamily.exists_iterate_close_to_constant F 0))
  have hg := h_loc_4271 E double_block_equiv_1 F
  set b := isi_100 F.B with h_arg_11181
  set rr : ℝ := (F.r : ℝ) with h_arg_7673
  set d : ℝ := (Fintype.card E.w.D : ℝ) with h_arg_11332
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := matrix_norm_nonneg _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.norm_base_sq_le_card_mul_scale (le_trans (by omega) specialize_rename_eq_aeval.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have h_linIndep_34 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.index_le_scale
  have h_loc_13288 : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have rea_104 : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 h_linIndep_34 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 rea_104 (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_5451 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := h_le_5885
  have spe_100 : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have hlo_102 : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have h_le_3225 : 0 < E.Z ^ k := pow_pos h_diff k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ adj_101]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have h_loc_5685 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ h_diff (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have noe_100 : 2 * b * dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F F.r)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • PlaceFamily.exists_iterate_close_to_constant F 0)) := hg
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
