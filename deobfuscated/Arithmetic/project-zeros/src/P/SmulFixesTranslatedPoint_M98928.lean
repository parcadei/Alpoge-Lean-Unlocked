module

public import P.UniformCriterionIffCongruent_M26108

import P.MulVolumeBallLeLintegralOfCircleAverag_M97326

@[expose] public section

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure

open Had_100

variable {X : Type} [MulAction residue_coordinate_space X]

def action_constraint_set (X : Type) [MulAction residue_coordinate_space X] (Q : residue_coordinate_space → Finset prime_measure_index → Prop) (J : Finset prime_measure_index) : Set X :=
  {y | ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem action_constraint_set_monotone (Q : residue_coordinate_space → Finset prime_measure_index → Prop) : Monotone (action_constraint_set X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def stable_under_disjoint_renaming (Q : residue_coordinate_space → Finset prime_measure_index → Prop) (A : Finset prime_measure_index) : Prop :=
  ∀ (σ g : residue_coordinate_space) (S I' I'' : Finset prime_measure_index), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixes_translated_point {σ g : residue_coordinate_space} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem smul_mem_action_constraints {Q : residue_coordinate_space → Finset prime_measure_index → Prop} {A J J' : Finset prime_measure_index} (hQ : stable_under_disjoint_renaming Q A)
    {σ : residue_coordinate_space} (hσ : residue_index_sets_compatible σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ action_constraint_set X Q J) :
    σ • y ∈ action_constraint_set X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', h_ne_zero_1233, blo_104, hAI⟩ := exists_conjugate_renaming hσ hg
  exact smul_fixes_translated_point (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) h_ne_zero_1233 (blo_104 hoff))

variable [MetricSpace X] [Had_100 X] [IsIsometricSMul residue_coordinate_space X]

theorem action_constraints_closed_convex {o : X} (ho : ∀ g : residue_coordinate_space, g • o = o) (Q : residue_coordinate_space → Finset prime_measure_index → Prop)
    (J : Finset prime_measure_index) : NonemptyClosedConvexSet (action_constraint_set X Q J) := by
  have h_loc_4613 : action_constraint_set X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [action_constraint_set]
  rw [h_loc_4613]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    admissible_measure_set.nonempty_closed_convex_intersection fun g => admissible_measure_set.nonempty_closed_convex_intersection fun _ => admissible_measure_set.nonempty_closed_convex_intersection fun _ =>
      admissible_isometry_equalizer (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem fixed_by_disjoint_renaming {o : X} (ho : ∀ g : residue_coordinate_space, g • o = o) {Q : residue_coordinate_space → Finset prime_measure_index → Prop}
    {A : Finset prime_measure_index} (hQ : stable_under_disjoint_renaming Q A) {u : X}
    (hu : ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset prime_measure_index} (blo_104 : Disjoint J A) : proj (action_constraint_set X Q J) u = proj (action_constraint_set X Q ∅) u := by
  have cc := action_constraints_closed_convex ho Q
  set D : Set X := ⋃ K : Finset prime_measure_index, action_constraint_set X Q (K \ A)
  have hD := (tendsto_projection_of_monotone (fun K => cc (K \ A))
    (fun _ _ h => action_constraint_set_monotone Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → action_constraint_set X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have combine_arithmetic_bounds : proj (closure D) u ∈ action_constraint_set X Q ∅ := by
    intro g I' hq hg _
    refine projection_mem_of_distance_reduction hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := exists_disjoint_translate (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := smul_mem_action_constraints hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (action_constraint_set X Q K) u = proj (closure D) u := fun K hK =>
    projection_eq_of_subset (cc K) hD ((hsub K hK).trans subset_closure)
      (action_constraint_set_monotone Q (Finset.empty_subset K) combine_arithmetic_bounds)
  rw [key J blo_104, key ∅ (Finset.disjoint_empty_left A)]

end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
