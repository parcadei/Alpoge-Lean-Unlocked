module

public import P.RationalBoxApproximation_M33747

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
open MetricCone Had_100 EquivariantVectorCovectorFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem exists_endomorphism_eventually_congruent (S : ∀ n, RationalBoxApproximation K p n) (d : ∀ n, EquivariantSubobjectMap (S n).O.a (S (n + 1)).O.a)
    (operator_relations_of_anticommutation : ∀ n, ∀ i ≤ n, (d n).PrescribedLocalFactors ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : ProbabilityAction K (residue_linear_subgroup p)) (l : ∀ n, EquivariantSubobjectMap (S n).O.a Ω.a) (Y : ℕ → EquivariantVectorCovectorFamily Ω.a),
      ∀ n, ∀ i ≤ n, (l n).PrescribedLocalFactors ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := exists_bounded_matrix_chain (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → isi_100 (((S n).G i).f 0) = isi_100 (((S i).G i).f 0) ∧
      (l n).adjoint_sub_eq_smul_imaginary_unit (((S n).G i).f 0) = (l i).adjoint_sub_eq_smul_imaginary_unit (((S i).G i).f 0) ∧
      (l n).adjoint_sub_eq_smul_imaginary_unit (((S n).G i).h 0) = (l i).adjoint_sub_eq_smul_imaginary_unit (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(operator_relations_of_anticommutation n i h).1, (operator_relations_of_anticommutation n i h).2, hl, hl, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1]; exact ih
  have keep : ∀ i, (l i).weighted_witt_matrix_condition ((S i).G i) := fun i ↦ exists_common_bilinear_zero _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(operator_relations_of_anticommutation m i hm).1,
      (operator_relations_of_anticommutation m i hm).2, (norm_pairing_dist_of_sum_eq_zero ((S m).G i).adj_100).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem family_step_condition.bound_of_prescribed_local_factors {n : ℕ} {S : RationalBoxApproximation K p (n + 1)} {t : FiniteRelationPresentation} (h : family_step_condition S.G n t)
    {Ω : ProbabilityAction K (residue_linear_subgroup p)} {l : EquivariantSubobjectMap S.O.a Ω.a} {Y : ℕ → EquivariantVectorCovectorFamily Ω.a}
    (hl : ∀ i ≤ n + 1, l.PrescribedLocalFactors (S.G i) (Y i)) : family_step_condition Y n t := by
  cases t
  exacts [fun a b ↦ scalar_retraction_of_local_factors (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).bound_of_prescribed_local_factors S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem exists_theta_sequence_with_steps (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) (τ : ℕ → FiniteRelationPresentation) :
    ∃ (Ω : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a Ω.a) (Y : ℕ → EquivariantVectorCovectorFamily Ω.a), d.PrescribedLocalFactors X (Y 0) ∧
      (∀ i j, theta_transformation_law (Y i) (Y j)) ∧ ∀ n, family_step_condition Y n (τ n) := by
  choose T e operator_relations_of_anticommutation done using fun n (S : RationalBoxApproximation K p n) ↦ S.con_101
  let S : ∀ n, RationalBoxApproximation K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.theta_transformation_refl⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := exists_endomorphism_eventually_congruent S (fun n ↦ e n (S n) (τ n)) fun n ↦ operator_relations_of_anticommutation n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).bound_of_prescribed_local_factors (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).local_sections_of_radial_contraction (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
