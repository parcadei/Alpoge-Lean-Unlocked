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
  fun _ _ blo_104 _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right blo_104)

def stable_under_disjoint_renaming (Q : residue_coordinate_space → Finset prime_measure_index → Prop) (A : Finset prime_measure_index) : Prop :=
  ∀ (σ g : residue_coordinate_space) (S I' I'' : Finset prime_measure_index), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixes_translated_point {σ g : residue_coordinate_space} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem smul_mem_action_constraints {Q : residue_coordinate_space → Finset prime_measure_index → Prop} {A J J' : Finset prime_measure_index} (hQ : stable_under_disjoint_renaming Q A) {σ : residue_coordinate_space}
    (hσ : residue_index_sets_compatible σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ action_constraint_set X Q J) : σ • y ∈ action_constraint_set X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', blo_104, hB⟩ := exists_conjugate_renaming hσ hg
  exact smul_fixes_translated_point (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (blo_104 hd))

variable [MetricSpace X] [Had_100 X] [IsIsometricSMul residue_coordinate_space X]

theorem action_constraints_closed_convex {o : X} (ho : ∀ g : residue_coordinate_space, g • o = o) (Q : residue_coordinate_space → Finset prime_measure_index → Prop) (J : Finset prime_measure_index) :
    NonemptyClosedConvexSet (action_constraint_set X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [action_constraint_set, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [stable_subset_smul g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem fixed_by_disjoint_renaming {o : X} (ho : ∀ g : residue_coordinate_space, g • o = o) {Q : residue_coordinate_space → Finset prime_measure_index → Prop} {A : Finset prime_measure_index}
    (hQ : stable_under_disjoint_renaming Q A) {u : X}
    (hu : ∀ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset prime_measure_index} (blo_104 : Disjoint J A) : proj (action_constraint_set X Q J) u = proj (action_constraint_set X Q ∅) u := by
  have cc := action_constraints_closed_convex ho Q
  let D : Set X := ⋃ J : Finset prime_measure_index, action_constraint_set X Q (J \ A)
  have hD : NonemptyClosedConvexSet (closure D) :=
    (tendsto_projection_of_monotone (fun J => cc (J \ A))
      (fun _ _ h => action_constraint_set_monotone Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → action_constraint_set X Q J ⊆ D := fun J blo_104 =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint blo_104])
  have fixed : proj (closure D) u ∈ action_constraint_set X Q ∅ := fun g I' q hg _ => by
    refine projection_mem_of_distance_reduction (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', scaled_box_comparison, hσ⟩ := exists_disjoint_translate (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at scaled_box_comparison
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, scaled_box_comparison.2.1.symm⟩
    have mem := smul_mem_action_constraints hQ hσ hA hy
    refine ⟨σ • y, sub J' scaled_box_comparison.2.1 mem, mem g I' q hg scaled_box_comparison.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have sta_101 : ∀ J, Disjoint J A → proj (action_constraint_set X Q J) u = proj (closure D) u := fun J blo_104 =>
    projection_eq_of_subset (cc J) hD ((sub J blo_104).trans subset_closure) (action_constraint_set_monotone Q (Finset.empty_subset J) fixed)
  rw [sta_101 J blo_104, sta_101 ∅ (Finset.disjoint_empty_left A)]

end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
