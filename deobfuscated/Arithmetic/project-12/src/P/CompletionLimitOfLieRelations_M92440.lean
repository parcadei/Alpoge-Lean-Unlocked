module

public import P.ExistsResidueSpecialization_M85227

@[expose] public section

noncomputable section
namespace Ari_102
namespace FiniteSets

theorem renaming_fixed_outside {g : Equiv.Perm (local_residue_space prime_measure_index)} {S : Finset prime_measure_index} (hg : Renaming g S) (ω : local_residue_space prime_measure_index)
    {n : prime_measure_index} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem residue_action_integral {g : Equiv.Perm (local_residue_space prime_measure_index)} {S I : Finset prime_measure_index} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : local_residue_space prime_measure_index) : exists_integral_tuple_of_valuation_bound I (g ω) ω :=
  funext fun n => renaming_fixed_outside hg ω (Finset.disjoint_right.1 hd n.2)

private theorem action_commutes_coordinates {g h : Equiv.Perm (local_residue_space prime_measure_index)} {S T : Finset prime_measure_index} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renaming_fixed_outside hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (residue_action_integral hh hd.symm ω)) ⟨n, hS⟩
  · rw [renaming_fixed_outside hg _ hS, renaming_fixed_outside hg _ hS, renaming_fixed_outside hh _ hn]

theorem disjoint_renamings_commute {g h : Equiv.Perm (local_residue_space prime_measure_index)} {S T : Finset prime_measure_index} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (action_commutes_coordinates hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact action_commutes_coordinates hg hh hd ω hn

theorem renaming_conj {s g : Equiv.Perm (local_residue_space prime_measure_index)} {T T' : Finset prime_measure_index} (hg : Renaming g T)
    (h_cont_47 : (exists_integral_tuple_of_valuation_bound T).move s = exists_integral_tuple_of_valuation_bound T') (hoff : (exists_common_exceptional_integer T).move s = exists_common_exceptional_integer T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_cont_47, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change exists_common_exceptional_integer T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change exists_integral_tuple_of_valuation_bound T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem finite_index_bound_antitone {I J : Finset prime_measure_index} (h : I ⊆ J) : exists_integral_tuple_of_valuation_bound J ≤ exists_integral_tuple_of_valuation_bound I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem trace_span_mono {Z Z' : RelationTerm prime_measure_index} (h : Z ≤ Z') : trace_span_of_paired_scalars Z ≤ trace_span_of_paired_scalars Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset prime_measure_index)

def completion_limit_of_lie_relations (S : Finset prime_measure_index) : Subgroup (configuration_permutation_subgroup prime_measure_index) :=
  trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I')) ⊓ (residue_permutation_subgroup (S \ (I \ I'))).subgroupOf (configuration_permutation_subgroup prime_measure_index)

variable {I I'}

theorem renaming_intersection_iff {S : Finset prime_measure_index} {g : configuration_permutation_subgroup prime_measure_index} :
    g ∈ completion_limit_of_lie_relations I I' S ↔ g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem relation_family_monotone : Monotone (completion_limit_of_lie_relations I I') := fun _ _ h _ hg =>
  renaming_intersection_iff.2 ⟨hg.1, (renaming_intersection_iff.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem relation_family_le_trace_span (S : Finset prime_measure_index) : completion_limit_of_lie_relations I I' S ≤ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, h_loc_25116⟩ := renaming_intersection_iff.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renaming_fixed_outside h_loc_25116 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem exists_commuting_conjugator (S : Finset prime_measure_index) {g : configuration_permutation_subgroup prime_measure_index} (hg : g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I'))) :
    ∃ s : configuration_permutation_subgroup prime_measure_index, s ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I') ∧ (∀ h ∈ completion_limit_of_lie_relations I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ completion_limit_of_lie_relations I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, exists_weight_parity_involution, scaled_box_comparison, supp⟩ := exists_negating_reindexing (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, homogeneous_component_mem_move⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (size n)) _ supp
  have h_subset_11 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    scaled_box_comparison.mono_right (hB.trans Finset.subset_union_left)
  have the_104 : (⟨s, _, hs⟩ : configuration_permutation_subgroup prime_measure_index) ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I') := residue_action_integral hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      h_subset_11 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, the_104, fun h hh => Subtype.ext ?_, T.image σ, renaming_intersection_iff.2 ⟨?_, ?_⟩⟩
  · refine disjoint_renamings_commute hs (renaming_intersection_iff.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, h_subset_11 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have filtration_compatibility := trace_span_mono (finite_index_bound_antitone (Finset.inter_subset_right (s₁ := I))) the_104
    exact mul_mem (mul_mem filtration_compatibility hg) (inv_mem filtration_compatibility)
  · have h_loc_1944 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn blo_104 => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm prime_measure_index => τ t) exists_weight_parity_involution
      exact Finset.disjoint_left.1 (h_subset_11 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, blo_104, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint h_loc_1944]
    exact renaming_conj hT (homogeneous_component_mem_move T).1 (homogeneous_component_mem_move T).2

end FiniteSets
end Ari_102
