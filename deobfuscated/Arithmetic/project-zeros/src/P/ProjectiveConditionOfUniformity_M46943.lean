module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ConeNormLeAddDist_M03134
public import P.EvaluationConditionSmul_M42866
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumMem_M44888
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.LocalMeasureComparison
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optional_index_exponent {M : ℕ} (n746359 power_bounds_of_rank_le : ℕ) : Option (Fin M) → ℕ
  | none => n746359
  | some _ => power_bounds_of_rank_le

instance indexed_modulus_ne_zero {M n746359 power_bounds_of_rank_le : ℕ} [NeZero n746359] [NeZero power_bounds_of_rank_le] :
    ∀ i : Option (Fin M), NeZero (optional_index_exponent (M := M) n746359 power_bounds_of_rank_le i)
  | none => ‹_›
  | some _ => ‹_›

def option_coordinate_family {D : Type} {M n746359 power_bounds_of_rank_le : ℕ} (U : characteristic_locus → mem_of_coordinate_extension D n746359) (T : Fin M → characteristic_locus → mem_of_coordinate_extension D power_bounds_of_rank_le) :
    ∀ i : Option (Fin M), characteristic_locus → mem_of_coordinate_extension D (optional_index_exponent n746359 power_bounds_of_rank_le i)
  | none => U
  | some k => T k

def option_coordinate_equiv (D : Type) (M n746359 power_bounds_of_rank_le : ℕ) :
    (mem_of_coordinate_extension D n746359 × (Fin M → mem_of_coordinate_extension D power_bounds_of_rank_le)) ≃ ∀ i : Option (Fin M), mem_of_coordinate_extension D (optional_index_exponent n746359 power_bounds_of_rank_le i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def option_galois_weight {M : ℕ} (a b : galois_weight_type L) : Option (Fin M) → galois_weight_type L
  | none => a
  | some _ => b

theorem projective_condition_of_uniformity (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q,
      siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω)) →
      projective_point_field_condition E.w.toExt E.sc.T F.distinguished_filtration ∧ projective_point_field_condition E.w.toExt E.sc.T (distinguished_measure_vector F) ∧
        dist (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F)) ProjectiveKobayashiChain.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.joint_coordinate_measure (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  obtain ⟨h_loc_15316, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have exists_map_of_commuting_action : E.EncodingSizeBounds F.m F.y F.q₁ := h_loc_15316 F.y (by simp) F.q₁ (by simp)
  have fs : E.EncodingSizeBounds F.m F.s F.q₁ := h_loc_15316 F.s (by simp) F.q₁ (by simp)
  have finite_of_separating_valuations : E.EncodingSizeBounds F.m F.residue_factors_through_zmod F.q := h_loc_15316 F.residue_factors_through_zmod (by simp) F.q (by simp)
  let vector_action_mul_apply : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (optional_index_exponent F.q F.q₁ i) := option_coordinate_family X₀ F.sequence_index_bound
  have blo_104 : siegel_uniformization_1 fun ω i => vector_action_mul_apply i ω := by
    have h' := siegel_uniformization_comp_equiv hU (option_coordinate_equiv E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := joint_iff_marginals_and_independence.1 blo_104
  have h_le_5451 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ map_zeta_ratio
  have h_le_4271 : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have h_loc_22474 : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact com_125.sum_empty_eq_zero u
  have scaled_box_comparison : ∀ a : galois_weight_type L, E.EncodingSizeBounds F.m a F.q₁ →
      projective_point_field_condition E.w.toExt E.sc.T (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound k)) := by
    intro a ha
    have ht := h₁ E h_loc_9427 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.sequence_index_bound (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact h_le_4271) h_loc_22474 (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, box_zero_eq_top] using ht.1
  have hfo : ∀ i, E.EncodingSizeBounds F.m (option_galois_weight (M := F.M) F.residue_factors_through_zmod F.s i) (optional_index_exponent F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact finite_of_separating_valuations
    · exact fs
  have height_affine_pair_le := h₁ E h_loc_9427 (ν := Option (Fin F.M)) (μ := Empty) F.m (option_galois_weight F.residue_factors_through_zmod F.s) (optional_index_exponent F.q F.q₁) vector_action_mul_apply
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) h_loc_22474 hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (option_galois_weight F.residue_factors_through_zmod F.s i) (optional_index_exponent F.q F.q₁ i) (vector_action_mul_apply i)) ∧
      bou_100 (vector_action_mul_apply i) (E.ℛ.pow_100 (option_galois_weight F.residue_factors_through_zmod F.s i) (optional_index_exponent F.q F.q₁ i) (vector_action_mul_apply i)) := by
    intro i
    have hTm : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (option_galois_weight F.residue_factors_through_zmod F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.preserved_under_nonneg_shift (vector_action_mul_apply i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (vector_action_mul_apply i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : prime_power_fiber_scaling_finset_sum Finset.univ (fun i => E.ℛ.pow_100 (option_galois_weight F.residue_factors_through_zmod F.s i) (optional_index_exponent F.q F.q₁ i) (vector_action_mul_apply i)) =
      E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F := by
    rw [huniv, uniformized_polar_family_bound h_loc_5357 (by simp) (fun i _ => hmem i),
      com_125.finset_sum_character_map h_loc_5357 _ _ (fun i _ => hmem i)]
    rfl
  have root_relations : projective_point_field_condition E.w.toExt E.sc.T (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F) := by
    rw [← hsum]
    simpa only [one_smul, h0, box_zero_eq_top] using height_affine_pair_le.1
  refine ⟨scaled_box_comparison F.y exists_map_of_commuting_action, scaled_box_comparison F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value _)) ?_
  refine (Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _).trans ?_
  rw [gauss_valuation_smul]
  exact mul_le_mul_of_nonneg_left root_relations.2 (NNReal.coe_nonneg _)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.LocalMeasureComparison

end
