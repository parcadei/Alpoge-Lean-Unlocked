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
  obtain ⟨Ω, l, comm, hip⟩ := exists_bounded_matrix_chain (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, isi_100 (((S n).G i).f 0) = isi_100 (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(operator_relations_of_anticommutation n i hn).1, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, ih]
  have the_104 : ∀ i, (l i).weighted_witt_matrix_condition ((S i).G i) := fun i =>
    exists_common_bilinear_zero _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(operator_relations_of_anticommutation n i hn).1, (operator_relations_of_anticommutation n i hn).2, by rw [← norm i n hn]; exact (norm_pairing_dist_of_sum_eq_zero ((S n).G i).adj_100).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (the_104 i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact map_prescribed_local_factors _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (operator_relations_of_anticommutation n i hn).1, comm], by rw [ih.2, (operator_relations_of_anticommutation n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem family_step_condition.bound_of_prescribed_local_factors {n : ℕ} {S : RationalBoxApproximation K p (n + 1)} {t : FiniteRelationPresentation} (h : family_step_condition S.G n t) {Ω : ProbabilityAction K (residue_linear_subgroup p)}
    {l : EquivariantSubobjectMap S.O.a Ω.a} {Y : ℕ → EquivariantVectorCovectorFamily Ω.a} (hl : ∀ i ≤ n + 1, l.PrescribedLocalFactors (S.G i) (Y i)) : family_step_condition Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => scalar_retraction_of_local_factors (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).bound_of_prescribed_local_factors S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem exists_theta_sequence_with_steps (O : ProbabilityAction K (residue_linear_subgroup p)) (X : EquivariantVectorCovectorFamily O.a) (τ : ℕ → FiniteRelationPresentation) :
    ∃ (Ω : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a Ω.a) (Y : ℕ → EquivariantVectorCovectorFamily Ω.a), d.PrescribedLocalFactors X (Y 0) ∧
      (∀ i j, theta_transformation_law (Y i) (Y j)) ∧ ∀ n, family_step_condition Y n (τ n) := by
  choose next d operator_relations_of_anticommutation done using fun n (S : RationalBoxApproximation K p n) => S.con_101 (τ n)
  let S : ∀ n, RationalBoxApproximation K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.theta_transformation_refl⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := exists_endomorphism_eventually_congruent S (fun n => d n (S n)) fun n => operator_relations_of_anticommutation n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).bound_of_prescribed_local_factors (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).local_sections_of_radial_contraction (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
