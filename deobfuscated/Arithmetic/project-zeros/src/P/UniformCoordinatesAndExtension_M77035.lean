module
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.OneLeUltrascaleHeight_M69196

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.OptionalRootIndices
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_arg_11469

variable {E : BlowupSequenceOpenCover L}

def measure_index_size (F : E.ArithmeticMeasureIndices) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance arithmetic_index_size_ne_zero (F : E.ArithmeticMeasureIndices) (i : Option (Fin F.M)) : NeZero (measure_index_size F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def indexed_characteristic_locus (F : E.ArithmeticMeasureIndices) : ∀ i : Option (Fin F.M), characteristic_locus → mem_of_coordinate_extension E.w.D (measure_index_size F i)
  | none => F.X
  | some k => F.sequence_index_bound k

theorem uniform_coordinates_and_extension (F : E.ArithmeticMeasureIndices) :
    siegel_uniformization_1 F.X ∧ E.coordinate_extension_condition F.sequence_index_bound ∧ (∀ k, siegel_uniformization_1 (E.add_residue_representatives F.X (F.sequence_index_bound k))) ∧ E.coordinate_extension_condition (indexed_characteristic_locus F) := by
  have hU := F.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨hX, hXs, -⟩ := (Ari_102.PrimeLocalAnalysis.uniform_pair_iff (E := F.X) (E' := fun ω k => F.sequence_index_bound k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (mem_of_coordinate_extension E.w.D F.q × (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁)) ≃ (mem_of_coordinate_extension E.w.D F.q × (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
    exact ((Ari_102.PrimeLocalAnalysis.uniform_pair_iff (E := E.add_residue_representatives F.X (F.sequence_index_bound k)) (E' := fun ω k => F.sequence_index_bound k ω)).1 h).1
  · let e : (mem_of_coordinate_extension E.w.D F.q × (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), mem_of_coordinate_extension E.w.D (measure_index_size F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => mem_of_coordinate_extension E.w.D (measure_index_size F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
    have h_loc_24996 : (fun o i => indexed_characteristic_locus F i o) = fun ω => e (F.X ω, fun k => F.sequence_index_bound k ω) := by
      funext o i
      cases i <;> rfl
    show siegel_uniformization_1 (fun o i => indexed_characteristic_locus F i o)
    rw [h_loc_24996]
    exact h

end h_arg_11469

theorem base_change_common_norm : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, ∀ j, isi_100 (F.arithmetic_analytic_parametrization_base_change j) = F.common_zero_iff_of_span_eq := by
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.ArchimedeanMeasure_2.exists_arithmetic_measure_indices (L := L)
  refine ⟨curve_point_vanishing_of_fiber_hypotheses, fun E hE F j => ?_⟩
  have h_loc_15316 : E.EncodingSizeBounds F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have inertia_action_of_finite_order : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.c := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  obtain ⟨hX, -, h_loc_10274, -⟩ := uniform_coordinates_and_extension F
  obtain ⟨g, hg⟩ := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.conj hX (h_loc_10274 j)
  unfold ArithmeticMeasureIndices.arithmetic_analytic_parametrization_base_change ArithmeticMeasureIndices.common_zero_iff_of_span_eq
  rw [← hg, ← (E.ℛ.eqv inertia_action_of_finite_order h_loc_15316.2.2.2.2) g F.X hX]
  have h := NormalizedMeasureAction.pairing_permutation_invariant (A := E.w.W) g (E.ℛ.pow_100 F.c F.q F.X) (E.ℛ.pow_100 F.c F.q F.X)
  rw [MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq, ← NormalizedMeasureAction.smul_eq_left_mul_matrix] at h
  exact (pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.OptionalRootIndices

end
