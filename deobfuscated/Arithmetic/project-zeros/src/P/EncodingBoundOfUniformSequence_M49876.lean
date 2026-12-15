module
public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumMem_M44888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def option_index_bound {M : ℕ} (n746359 power_bounds_of_rank_le : ℕ) : Option (Fin M) → ℕ
  | none => n746359
  | some _ => power_bounds_of_rank_le

instance auxiliary_modulus_ne_zero {M n746359 power_bounds_of_rank_le : ℕ} [NeZero n746359] [NeZero power_bounds_of_rank_le] :
    ∀ i : Option (Fin M), NeZero (option_index_bound (M := M) n746359 power_bounds_of_rank_le i)
  | none => ‹_›
  | some _ => ‹_›

def select_optional_coordinate {D : Type} {M n746359 power_bounds_of_rank_le : ℕ} (U : characteristic_locus → mem_of_coordinate_extension D n746359) (T : Fin M → characteristic_locus → mem_of_coordinate_extension D power_bounds_of_rank_le) :
    ∀ i : Option (Fin M), characteristic_locus → mem_of_coordinate_extension D (option_index_bound n746359 power_bounds_of_rank_le i)
  | none => U
  | some k => T k

def split_coordinate_equiv (D : Type) (M n746359 power_bounds_of_rank_le : ℕ) :
    (mem_of_coordinate_extension D n746359 × (Fin M → mem_of_coordinate_extension D power_bounds_of_rank_le)) ≃ ∀ i : Option (Fin M), mem_of_coordinate_extension D (option_index_bound n746359 power_bounds_of_rank_le i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem encoding_bound_of_uniform_sequence {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) {m m' : ℕ} {a b : galois_weight_type L}
    (ha : E.EncodingSizeBounds m a F.q) (hb : E.EncodingSizeBounds m' b F.q₁) (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q)
    (h_le_5730 : siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω))) (j : Fin F.M) :
    E.ℛ.pow_100 a F.q X₀ ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound k)) =
      (E.ℛ.pow_100 a F.q X₀ ⊞₂ E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound j)) ⊞₂
        prime_power_fiber_scaling_finset_sum (Finset.univ.erase j) (fun k => E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  let a' : Option (Fin F.M) → galois_weight_type L := fun i => match i with
    | none => a
    | some _ => b
  let vector_action_mul_apply : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (option_index_bound F.q F.q₁ i) := select_optional_coordinate X₀ F.sequence_index_bound
  have blo_104 : siegel_uniformization_1 fun ω i => vector_action_mul_apply i ω := by
    have h' := siegel_uniformization_comp_equiv h_le_5730 (split_coordinate_equiv E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := joint_iff_marginals_and_independence.1 blo_104
  have hx : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (a' i) (option_index_bound F.q F.q₁ i) (vector_action_mul_apply i)) ∧
      bou_100 (vector_action_mul_apply i) (E.ℛ.pow_100 (a' i) (option_index_bound F.q F.q₁ i) (vector_action_mul_apply i)) := by
    intro i
    rcases i with _ | k
    · have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha.2.2.2.1⟩
      exact ⟨E.ℛ.preserved_under_nonneg_shift X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m' b := ⟨hb.1, hb.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hb.2.2.2.1⟩
      exact ⟨E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.sequence_index_bound k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hX'.2 hx
  have ha0 : E.ℛ.pow_100 a F.q X₀ ∈ 𝒦 := hmem none
  have analytic_polynomial_condition_of_special_linear : ∀ k, E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound k)) =
      E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound j) ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.erase j) (fun k => E.ℛ.pow_100 b F.q₁ (F.sequence_index_bound k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact uniformized_polar_family_bound h_loc_5357 hj (fun i _ => analytic_polynomial_condition_of_special_linear i)
  rw [hsplit]
  exact (AdditivePairingCone.indep_pair_reassoc h_loc_5357 ha0 (analytic_polynomial_condition_of_special_linear j) (com_125.finset_sum_mem h_loc_5357 _ (fun i _ => analytic_polynomial_condition_of_special_linear i))).symm

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1

end
