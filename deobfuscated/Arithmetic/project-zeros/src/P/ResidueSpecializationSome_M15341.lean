module
public import P.EvaluationConditionSmul_M42866
import P.ExistsUniformWittBound_M69127
import P.PadicCoefficientPi_M81318
import P.PrimePowerLiftConditionReindex_M74183
import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticCardinality

theorem residue_specialization_none (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (ω : characteristic_locus) :
    E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X none ω = E.exists_residue_specialization r (X none) ω := by
  simp [BlowupSequenceOpenCover.matrix_prime_power_coordinates, augmented_integer_matrix_1, Fintype.sum_option]

theorem residue_specialization_some (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (k : μ) (ω : characteristic_locus) :
    E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X (some k) ω = E.exists_residue_specialization r (X none) ω + E.exists_residue_specialization r (X (some k)) ω := by
  simp [BlowupSequenceOpenCover.matrix_prime_power_coordinates, augmented_integer_matrix_1, Fintype.sum_option]

end ArithmeticCardinality

open ArithmeticCardinality

theorem top : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    ∃ W : Option (Fin F.M) → characteristic_locus → mem_of_coordinate_extension E.w.D E.top, E.coordinate_extension_condition W ∧
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (W i) ω ≠ E.matrix_prime_power_coordinates (augmented_integer_matrix_1 (Fin F.M)) (2 * F.r) F.indexed_characteristic_locus i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (E.add_residue_representatives F.X (F.sequence_index_bound j)) ω ≠ E.exists_residue_specialization (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := NumberFieldMeasure_10.exists_uniform_witt_bound (L := L)
  obtain ⟨c₂, h₂⟩ := exists_uniform_differential_point_bound_1 (L := L)
  obtain ⟨c₃, h₃⟩ := joint_residue_probability_bound (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (by omega)
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (by omega)
  obtain ⟨-, h_le_8100, -, -⟩ := h₂ E h_loc_11752 F
  have h_loc_3180 : ∀ i, E.RelativeDifferentialPointData F.m (2 * F.r) (F.measure_index_size i) := by
    intro i
    cases i with
    | none => exact h_le_8100 F.q (by simp)
    | some _ => exact h_le_8100 F.q₁ (by simp)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.m_le_z
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, h_loc_36⟩ := arithmetic_indices_spec F
  obtain ⟨sequence_index_bound, hXs, h_arg_6361⟩ := h₁ E h_loc_9427 F.m (2 * F.r) F.measure_index_size F.indexed_characteristic_locus hr h_loc_3180 h_loc_36
  obtain ⟨hW, hWr⟩ := NumberFieldMeasure_10.coordinate_extension_condition_map E (augmented_integer_matrix_1 (Fin F.M)) sequence_index_bound (Or.inr rfl) hXs
  have key : ∀ i ω, E.exists_residue_specialization (2 * F.r) (fun ω => ∑ j, augmented_integer_matrix_1 (Fin F.M) i j • sequence_index_bound j ω) ω =
      E.matrix_prime_power_coordinates (augmented_integer_matrix_1 (Fin F.M)) (2 * F.r) sequence_index_bound i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (ResidueSums.frame_weight_nonneg _).trans (h_arg_6361 none)
  refine ⟨fun i ω => ∑ j, augmented_integer_matrix_1 (Fin F.M) i j • sequence_index_bound j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [residue_specialization_none]
      linarith [h_arg_6361 none]
    | some k =>
      simp only [residue_specialization_some]
      refine (ResidueSums.measure_le_add_of_cover (B := fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound none) ω ≠ E.exists_residue_specialization (2 * F.r) (F.indexed_characteristic_locus none) ω)
        (C := fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound (some k)) ω ≠ E.exists_residue_specialization (2 * F.r) (F.indexed_characteristic_locus (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [h_arg_6361 none, h_arg_6361 (some k)]
  · beta_reduce
    simp only [key, residue_specialization_some]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : siegel_uniformization_1 (fun o => (F.X o, F.sequence_index_bound j o)) := by
      let f : (mem_of_coordinate_extension E.w.D F.q × (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁)) →+ (mem_of_coordinate_extension E.w.D F.q × mem_of_coordinate_extension E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => mem_of_coordinate_extension E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact siegel_uniformization_1.comp F.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hs)
    have h_loc_1740 := (h₃ E h_loc_13482 (2 * F.r) F.q F.q₁ F.X (F.sequence_index_bound j) hU hq₁).2
    have submodule_independence : thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound none) ω ≠ E.exists_residue_specialization (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := h_arg_6361 none
    have finite_module_eq : thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound (some j)) ω ≠ E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω) ≤ E.sc.τ / 32 :=
      h_arg_6361 (some j)
    have hC : thi_100 (fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound none) ω ≠ E.exists_residue_specialization (2 * F.r) F.X ω ∨
        E.exists_residue_specialization (2 * F.r) (sequence_index_bound (some j)) ω ≠ E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (ResidueSums.measure_le_add_of_cover (B := fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound none) ω ≠ E.exists_residue_specialization (2 * F.r) F.X ω)
        (C := fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound (some j)) ω ≠ E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (ResidueSums.measure_le_add_of_cover (B := fun ω => E.exists_residue_specialization (2 * F.r) (E.add_residue_representatives F.X (F.sequence_index_bound j)) ω ≠
        E.exists_residue_specialization (2 * F.r) F.X ω + E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω)
        (C := fun ω => E.exists_residue_specialization (2 * F.r) (sequence_index_bound none) ω ≠ E.exists_residue_specialization (2 * F.r) F.X ω ∨
          E.exists_residue_specialization (2 * F.r) (sequence_index_bound (some j)) ω ≠ E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1

end
