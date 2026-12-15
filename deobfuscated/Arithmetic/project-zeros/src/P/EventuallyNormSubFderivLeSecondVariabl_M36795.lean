module

public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open scoped NNReal

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.FiniteWeights_9

open MetricCone Had_100

variable {Γ Δ Θ : Type}

theorem random_variable_relation_refl (Z : characteristic_locus → Γ) : observable_relation Z Z := fun _ _ h => h
theorem observable_relation_prime_power_zero_one (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z (exi_114 Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem coordinate_pair_relation (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation Z' (exi_114 Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem observable_relation_comp_1 (f : Γ → Δ) (Z : characteristic_locus → Γ) : observable_relation (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
theorem joint_independence_left {Z : characteristic_locus → Γ} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Z (exi_114 Y Y')) :
    Indep Z Y := h.mono (random_variable_relation_refl Z) (observable_relation_prime_power_zero_one Y Y')
theorem indep_right_of_joint {Z : characteristic_locus → Γ} {Y : characteristic_locus → Δ} {Y' : characteristic_locus → Θ} (h : Indep Z (exi_114 Y Y')) :
    Indep Z Y' := h.mono (random_variable_relation_refl Z) (coordinate_pair_relation Y Y')

theorem exists_reindex_disjoint_dependencies {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') :
    ∃ (g : residue_coordinate_space) (I I' : Finset prime_measure_index),
    Disjoint I I' ∧ DependsOn (prime_power_lift_condition_reindex g Z) (I : Set prime_measure_index) ∧ DependsOn (prime_power_lift_condition_reindex g Z') (I' : Set prime_measure_index) :=
  let ⟨g, I, hI, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact FiniteMeasureModels.frame_matrix_congr fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), h_linIndep_45 true, h_linIndep_45 false⟩
theorem depends_on_of_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I : Set prime_measure_index} (h : DependsOn Z I)
    (h' : observable_relation Z' Z) : DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem residue_reindex_preserves_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z' Z) (g : residue_coordinate_space) :
    observable_relation (prime_power_lift_condition_reindex g Z') (prime_power_lift_condition_reindex g Z) := fun _ _ e => h _ _ e

variable [Fintype Γ]

theorem exists_disjoint_reindexing {E E' : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = E' ∧ prime_power_lift_condition_reindex g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.exi_114 h.1 h.2.1) (Loc.exi_114 h'.1 h'.2.1)
    fun c => by simp only [exi_114, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, hle_121.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, exi_114, prime_power_lift_condition_reindex] using hg⟩

theorem norm_eq_of_equivalent_events {K : Type} [Field K] {W : NormalizedMeasureAction K} {x : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x)
    {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E') : isi_100 (x E) = isi_100 (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hle_121.1 fun c => by rw [hE.2, hle_121.2]
  have trigonometric_block_error_bound : g • (0 : W.M.F) = 0 := by
    simpa only [MetricCone.zero_smul'] using smul_comm g (0 : NNReal) (0 : W.M.F)
  rw [← hg, ← hx g E hE, isi_100, isi_100, ← dist_smul g (x E) 0, trigonometric_block_error_bound]

variable [AddCommGroup Γ]

theorem shift {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (κ : Δ → Γ) :
    siegel_uniformization_1 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.finite_polynomial_system_estimate hE fun z => Equiv.addRight (κ z)

structure IndependentTriple (A D : characteristic_locus → Γ) (Z : characteristic_locus → Δ) : Prop where
  siegel_uniformization : siegel_uniformization_1 A
  siegel_uniformization_data : siegel_uniformization_1 D
  indA : Indep A (exi_114 D Z)
  coordinate_derivation_criterion : Indep D Z

theorem homogeneous_tangent_relation {A : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hA : siegel_uniformization_1 A) (h : Indep A Z) :
    ∃ D, IndependentTriple A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_independent_subset_rank_bound Γ (Loc.exi_114 hA.1 h.2.1)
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
  have h' := shift h.siegel_uniformization h.indA κ; ⟨h'.1, h.siegel_uniformization_data, h'.2, h.coordinate_derivation_criterion⟩

theorem right (κ : Δ → Γ) : IndependentTriple A (fun ω => D ω + κ (Z ω)) Z :=
  have h' := shift h.siegel_uniformization_data h.coordinate_derivation_criterion κ
  ⟨h.siegel_uniformization, h'.1, h.indA.mono (random_variable_relation_refl A) fun _ _ e => by simp_all [exi_114], h'.2⟩

end IndependentTriple

end Ari_102.PrimeLocalAnalysis.FiniteWeights_9
