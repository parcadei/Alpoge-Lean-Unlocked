module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteWeights_9
open MetricCone Had_100
variable {Γ Δ Θ : Type}

theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ e => e
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem observable_relation_comp_1 (f : Γ → Δ) (Z : characteristic_locus → Γ) : observable_relation (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem joint_independence_left {Z : characteristic_locus → Γ} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Z (exi_114 Y Y')) : Indep Z Y :=
  h.mono (random_variable_relation_refl Z) (observable_relation_prime_power_zero_one Y Y')
theorem indep_right_of_joint {Z : characteristic_locus → Γ} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Z (exi_114 Y Y')) : Indep Z Y' :=
  h.mono (random_variable_relation_refl Z) (coordinate_pair_relation Y Y')

theorem exists_reindex_disjoint_dependencies {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : ∃ (g : residue_coordinate_space) (I I' : Finset prime_measure_index),
    Disjoint I I' ∧ DependsOn (prime_power_lift_condition_reindex g Z) (I : Set prime_measure_index) ∧ DependsOn (prime_power_lift_condition_reindex g Z') (I' : Set prime_measure_index) := by
  obtain ⟨B, hB, hB'⟩ := h.periodic_relation_of_coefficients
  have back : ∀ {Θ : Type} {Y : RelationTerm prime_measure_index} {V : characteristic_locus → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← RelationTerm.move_le_move_iff B.g.1, ker_reindex_eq_move, ← RelationTerm.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.prime_power_lift_condition_reindex B.g⁻¹).polynomial_subalgebra_restriction
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, depends_on_iff_kernel_condition.2 (back hB),
    depends_on_iff_kernel_condition.2 ((integral_exceptional_join A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem depends_on_of_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I : Set prime_measure_index} (h : DependsOn Z I) (h' : observable_relation Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem residue_reindex_preserves_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z' Z) (g : residue_coordinate_space) : observable_relation (prime_power_lift_condition_reindex g Z') (prime_power_lift_condition_reindex g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem exists_disjoint_reindexing {E E' : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' ∧ prime_power_lift_condition_reindex g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.exi_114 h.2.1) (hle_121.1.exi_114 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, hle_121.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem norm_eq_of_equivalent_events {K : Type} [Field K] {W : NormalizedMeasureAction K} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') : isi_100 (x E) = isi_100 (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hle_121.1 fun c => by rw [hE.2, hle_121.2]
  rw [← hx g E hE, isi_100, isi_100, ← dist_smul g, pri_109]

variable [AddCommGroup Γ]
theorem shift {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (κ : Δ → Γ) :
    siegel_uniformization_1 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.finite_polynomial_system_estimate hE fun z => Equiv.addRight (κ z)

structure IndependentTriple (A D : characteristic_locus → Γ) (Z : characteristic_locus → Δ) : Prop where
  siegel_uniformization : siegel_uniformization_1 A
  siegel_uniformization_data : siegel_uniformization_1 D
  indA : Indep A (exi_114 D Z)
  coordinate_derivation_criterion : Indep D Z

theorem homogeneous_tangent_relation {A : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hA : siegel_uniformization_1 A) (h : Indep A Z) : ∃ D, IndependentTriple A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_independent_subset_rank_bound Γ (hA.1.exi_114 h.2.1)
  exact ⟨D, hA, hD, (ind.indep_pair_reassoc h).2, indep_right_of_joint ind⟩

namespace IndependentTriple
variable {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : IndependentTriple A D Z)
include h
omit [AddCommGroup Γ] in
theorem indep_pair : Indep D (exi_114 A Z) := (h.indA.indep_pair_reassoc h.coordinate_derivation_criterion).2
omit [AddCommGroup Γ] in
theorem observable_independence : Indep A Z := indep_right_of_joint h.indA
omit [AddCommGroup Γ] in
theorem eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 A D) := uniform_pair_iff.2 ⟨h.siegel_uniformization, h.siegel_uniformization_data, joint_independence_left h.indA⟩
theorem left (κ : Γ × Δ → Γ) : IndependentTriple (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.siegel_uniformization h.indA κ).1, h.siegel_uniformization_data, (shift h.siegel_uniformization h.indA κ).2, h.coordinate_derivation_criterion⟩
theorem right (κ : Δ → Γ) : IndependentTriple A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.siegel_uniformization, (shift h.siegel_uniformization_data h.coordinate_derivation_criterion κ).1,
    h.indA.mono (random_variable_relation_refl A) (observable_relation_comp_1 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (exi_114 D Z)),
    (shift h.siegel_uniformization_data h.coordinate_derivation_criterion κ).2⟩
end IndependentTriple

end Ari_102.PrimeLocalAnalysis.FiniteWeights_9
