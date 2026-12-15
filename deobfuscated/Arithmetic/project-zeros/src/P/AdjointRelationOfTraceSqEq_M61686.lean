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

theorem IntegralMatrixHypotheses.plane_interpolation_bound (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses A T) : S = T := by
  have h := congrArg (fun w : Mri_100 L => w.step 1) (Flat.plane_interpolation_bound hS.rep hT.rep)
  simpa only [step_indicator _ one_pos le_rfl] using h

theorem IntegralMatrixHypotheses.congr (hS : Φ.IntegralMatrixHypotheses A S) (h : A = B) : Φ.IntegralMatrixHypotheses B S := h ▸ hS

theorem adj_100 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : compatible_ring_filtrations x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.plane_interpolation_bound h (Flat.exists_bounded_local_ideal_expansion Φ)

theorem the_104 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : weighted_witt_matrix_condition x y z := by
  rw [(adj_100 hx hy).filtration_split_iff, Φ.independent_sum_matrix_estimate hz hx, Φ.independent_sum_matrix_estimate hz hy]
  simp [integral_neg]

theorem submodule_limit_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : compatible_ring_filtrations x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.mea_102 hx).neg (Φ.memLp hx).neg
  rw [(adj_100 hx hy').eq_of_compatible_weighted_pair h (the_104 hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem integral_matrix_hypotheses_empty_bot (Φ : Flat L ν) : Φ.IntegralMatrixHypotheses ∅ ⊥ := by
  obtain ⟨S, hS⟩ := exists_power_series_eval_hom Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra eva_108
    have wed_100 := Con_101.strict (bot_lt_iff_ne_bot.2 eva_108)
    rw [hS.transfer_of_surjective_reindexing, CompleteValuedLattice.val_bot] at wed_100
    simp at wed_100
  exact e ▸ hS

theorem integral_matrix_univ_top (Φ : Flat L ν) : Φ.IntegralMatrixHypotheses univ ⊤ := by
  obtain ⟨S, hS⟩ := exists_power_series_eval_hom Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra eva_108
    have wed_100 := Con_101.strict (lt_top_iff_ne_top.2 eva_108)
    rw [hS.transfer_of_surjective_reindexing, flat_measure_univ Φ] at wed_100
    exact lt_irrefl (paired_integrals_eq_diagonal L) wed_100
  exact e ▸ hS

theorem IntegralMatrixHypotheses.integral_hypotheses_finite_union {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.IntegralMatrixHypotheses (E j) (U j)) : Φ.IntegralMatrixHypotheses (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_matrix_hypotheses_empty_bot Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).ana_100 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IntegralMatrixHypotheses.is_compl_step_of_mass_zero (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.log_quadratic_bound hT).congr (inter_compl_self A)).plane_interpolation_bound (integral_matrix_hypotheses_empty_bot Φ))
    (((hS.ana_100 hT).congr (union_compl_self A)).plane_interpolation_bound (integral_matrix_univ_top Φ))

theorem IntegralMatrixHypotheses.split {U : L} (hS : Φ.IntegralMatrixHypotheses A S) (hT : Φ.IntegralMatrixHypotheses Aᶜ T) (hU : Φ.IntegralMatrixHypotheses B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.log_quadratic_bound hS).ana_100 (hU.log_quadratic_bound hT)).congr (inter_union_compl B A)).plane_interpolation_bound hU).symm

theorem rep_of_level_sets (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.IntegralMatrixHypotheses (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← Mri_100.ext (funext fun a => (represents_superlevel_step hy a).plane_interpolation_bound (h a))]
  exact hy

theorem represents_ultralimit_scalar_action (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.represents_ultralimit_scalar_action c) := by
  refine rep_of_level_sets ((Φ.mea_102 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [shift_step]
  refine (represents_superlevel_step hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem Pai_100.exists_flat_representatives {L : Type*} [CompleteValuedLattice L] {J : Type} [Fintype J] {x x' : J → Mri_100 L}
    (h : Pai_100 x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : Pai_100 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.adj_100 j, (h.adj_100 j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.the_104 i k
    · exact (h.the_104 i k).symm
    · exact ⟨(h.the_104 i k).1.symm, (h.the_104 i k).2.symm⟩
    · exact ⟨(h.the_104 i k).2.symm, (h.the_104 i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.exists_finite_measure_representation
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.submodule_limit_neg (hΦ (.inl j)) (hΦ (.inr j)) (h.adj_100 j)⟩⟩

end Ari_102.Mri_100
