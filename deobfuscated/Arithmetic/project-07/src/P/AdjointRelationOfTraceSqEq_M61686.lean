module

public import P.ExistsBoundedLocalIdealExpansion_M65247
public import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100
open MetricCone
namespace Flat
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : Mri_100 L} {A B : Set Ω} {S T : L}

theorem IntegralMatrixHypotheses.plane_interpolation_bound (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem IntegralMatrixHypotheses.congr (hS : Φ.IntegralMatrixHypotheses A S) (h : A = B) : Φ.IntegralMatrixHypotheses B S := h ▸ hS

theorem adj_100 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : compatible_ring_filtrations x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact plane_interpolation_bound this Φ.exists_bounded_local_ideal_expansion

theorem the_104 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : weighted_witt_matrix_condition x y z := by
  rw [(adj_100 hx hy).filtration_split_iff, Φ.independent_sum_matrix_estimate hz hx, Φ.independent_sum_matrix_estimate hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem submodule_limit_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : compatible_ring_filtrations x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.mea_102 hx).neg (Φ.memLp hx).neg
  rwa [(adj_100 hx hu).eq_of_compatible_weighted_pair h (the_104 hx hu hy)]

variable [IsFiniteMeasure ν]
theorem integral_matrix_hypotheses_empty_bot (Φ : Flat L ν) : Φ.IntegralMatrixHypotheses ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.exists_power_series_eval_hom .empty
  rwa [← CompleteValuedLattice.eq_bot_of_val_nonpos_1 (a := S) (by rw [hS.transfer_of_surjective_reindexing, measureReal_empty])]

theorem integral_matrix_univ_top (Φ : Flat L ν) : Φ.IntegralMatrixHypotheses univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.exists_power_series_eval_hom .univ
  rwa [← CompleteValuedLattice.eq_top_of_le_val (a := S) (by rw [hS.transfer_of_surjective_reindexing, Φ.flat_measure_univ])]

theorem IntegralMatrixHypotheses.integral_hypotheses_finite_union {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.IntegralMatrixHypotheses (E j) (U j)) :
    Φ.IntegralMatrixHypotheses (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.integral_matrix_hypotheses_empty_bot
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).ana_100 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IntegralMatrixHypotheses.is_compl_step_of_mass_zero (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.log_quadratic_bound hT).congr (inter_compl_self A)).plane_interpolation_bound Φ.integral_matrix_hypotheses_empty_bot),
    codisjoint_iff.2 (((hS.ana_100 hT).congr (union_compl_self A)).plane_interpolation_bound Φ.integral_matrix_univ_top)⟩

theorem IntegralMatrixHypotheses.split {U : L} (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses Aᶜ T) (hU : Φ.IntegralMatrixHypotheses B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.plane_interpolation_bound (((hU.log_quadratic_bound hS).ana_100 (hU.log_quadratic_bound hT)).congr (inter_union_compl B A))

theorem rep_of_level_sets (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.IntegralMatrixHypotheses (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from Mri_100.ext (funext fun a => (h a).plane_interpolation_bound (represents_superlevel_step hu a))]

theorem represents_ultralimit_scalar_action (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.represents_ultralimit_scalar_action c) :=
  rep_of_level_sets ((Φ.mea_102 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (represents_superlevel_step hx (a - c)).congr (by ext ω; simp)
end Flat

theorem Pai_100.exists_flat_representatives {L : Type*} [CompleteValuedLattice L] {J : Type} [Fintype J] {x x' : J → Mri_100 L} (h : Pai_100 x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : Pai_100 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.adj_100 j
      | inr j => exact (h.adj_100 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.the_104 i j, (h.the_104 i j).symm, (h.the_104 i j).imp weighted_witt_matrix_condition.symm weighted_witt_matrix_condition.symm,
        (h.the_104 i j).symm.imp weighted_witt_matrix_condition.symm weighted_witt_matrix_condition.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.exists_finite_measure_representation
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.submodule_limit_neg (rep (.inl j)) (rep (.inr j)) (h.adj_100 j)⟩⟩

end Ari_102.Mri_100
