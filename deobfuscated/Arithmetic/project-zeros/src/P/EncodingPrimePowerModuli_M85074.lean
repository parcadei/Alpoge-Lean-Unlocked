module

public import P.MeasureOrLe_M28963
public import P.EncodingCoordinateBound_M86784
public import P.JointUniformizationModulusBound_M61650
public import P.ResidueAlgebraMapMul_M37888
public import P.DistMidpointLe_M96460

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceDistributions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def add_residues_on (E : BlowupSequenceOpenCover L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.add_residue_representatives (V (some k)) (V none) else V (some k)

theorem encoding_prime_power_moduli (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : galois_weight_type L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hc : 1 ≤ E.nat_matrix_to_real)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (h_loc_15316 : ∀ i, E.EncodingSizeBounds m s (q i))
    (h_le_8100 : ∀ i, E.RelativeDifferentialPointData m r (q i)) (hV : E.coordinate_extension_condition V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (h_loc_1740 : thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives (V (some k)) (V none)) o ≠
      E.w.conjugate_integer_family 1 (V (some k)) o + E.w.conjugate_integer_family 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (add_residues_on E (insert k S) V)))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => s) q (add_residues_on E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have blo_104 : ∀ T : Finset μ, E.coordinate_extension_condition (add_residues_on E T V) := by
    intro T
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hV (NumberFieldMeasureSpace.optional_coordinate_equiv E.w.D T q)
    have he : (fun o i => add_residues_on E T V i o) =
        fun o => NumberFieldMeasureSpace.optional_coordinate_equiv E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [add_residues_on, NumberFieldMeasureSpace.optional_coordinate_equiv, NumberFieldMeasureSpace.translate_selected_coordinates, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [add_residues_on, NumberFieldMeasureSpace.optional_coordinate_equiv, NumberFieldMeasureSpace.translate_selected_coordinates, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold BlowupSequenceOpenCover.coordinate_extension_condition
    rw [he]
    exact h
  have eva_108 : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.residue_family_element (fun _ => s) q (add_residues_on E T V) =
      (E.ℛ.pow_100 s (q (some k)) (add_residues_on E T V (some k)) ⊞₂ E.ℛ.pow_100 s (q none) (V none)) ⊞₂
        prime_power_fiber_scaling_finset_sum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.pow_100 s (q i) (add_residues_on E T V i)) := by
    intro T
    unfold BlowupSequenceOpenCover.residue_family_element
    exact (NumberFieldMeasureSpace.encoding_coordinate_bound_1 E (fun _ => s) q (add_residues_on E T V) h_loc_15316 (blo_104 T)).sum_character_erase_pair
      (Finset.mem_univ _) (Finset.mem_univ _) eva_108
  have h_mem_588 : prime_power_fiber_scaling_finset_sum ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.pow_100 s (q i) (add_residues_on E (insert k S) V i)) =
      prime_power_fiber_scaling_finset_sum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.pow_100 s (q i) (add_residues_on E S V i)) := by
    apply PrimeMeasureTheory_1.finset_sum_character_congr_1
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : add_residues_on E (insert k S) V (some j) = add_residues_on E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [add_residues_on, hj, hjk]
      rw [h1]
  have val_151 : add_residues_on E (insert k S) V (some k) = E.add_residue_representatives (V (some k)) (V none) := by
    simp [add_residues_on]
  have matrix_comparison_of_local_data : add_residues_on E S V (some k) = V (some k) := by
    simp [add_residues_on, hk]
  rw [hsplit (insert k S), hsplit S, h_mem_588, val_151, matrix_comparison_of_local_data]
  refine (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans ?_
  refine (com_125.dist_midpoint_le _ _ _).trans ?_
  have hXY : siegel_uniformization_1 (exi_114 (V (some k)) (V none)) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.FiniteFieldMeasure.uniform_pair_of_ne V hV eva_108
  have hX' : siegel_uniformization_1 (E.add_residue_representatives (V (some k)) (V none)) :=
    (hXY.siegel_uniformization_add_right_function (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).exists_level_three_translate
  have ht := ArithmeticMeasure_1.uniformization_of_encoding_bounds E (h_loc_15316 (some k))
  exact E.ℛ.joint_uniformization_modulus_bound hc ht ht (fun _ _ _ => le_rfl) (h_loc_15316 (some k)).2.2.2.2 (h_loc_15316 none).2.2.2.2
    (h_loc_15316 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using h_loc_1740)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_4

end
