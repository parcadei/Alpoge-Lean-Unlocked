module

public import P.ExistsResidueSpecialization_M85227

@[expose] public section

noncomputable section
namespace Ari_102
namespace FiniteSets

private theorem relation_of_eq_on_coordinates {I : Finset prime_measure_index} {ω ω' : local_residue_space prime_measure_index} (h : ∀ n ∈ I, ω n = ω' n) :
    exists_integral_tuple_of_valuation_bound I ω ω' := funext fun n => h n n.2

theorem renaming_fixed_outside {g : Equiv.Perm (local_residue_space prime_measure_index)} {S : Finset prime_measure_index} (hg : Renaming g S)
    (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem residue_action_integral {g : Equiv.Perm (local_residue_space prime_measure_index)} {S I : Finset prime_measure_index} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : local_residue_space prime_measure_index) : exists_integral_tuple_of_valuation_bound I (g ω) ω :=
  relation_of_eq_on_coordinates fun _ hn => renaming_fixed_outside hg ω (Finset.disjoint_right.1 hd hn)

private theorem action_commutes_coordinates {g h : Equiv.Perm (local_residue_space prime_measure_index)} {S T : Finset prime_measure_index} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : local_residue_space prime_measure_index) {n : prime_measure_index} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (residue_action_integral hh hd.symm ω)) ⟨n, hS⟩).trans
      (renaming_fixed_outside hh _ hn).symm
  · simp [renaming_fixed_outside hg _ hS, renaming_fixed_outside hh _ hn]

theorem disjoint_renamings_commute {g h : Equiv.Perm (local_residue_space prime_measure_index)} {S T : Finset prime_measure_index} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (action_commutes_coordinates hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact action_commutes_coordinates hg hh hd ω hn

theorem renaming_conj {s g : Equiv.Perm (local_residue_space prime_measure_index)} {T T' : Finset prime_measure_index} (hg : Renaming g T)
    (h_cont_47 : (exists_integral_tuple_of_valuation_bound T).move s = exists_integral_tuple_of_valuation_bound T') (hoff : (exists_common_exceptional_integer T).move s = exists_common_exceptional_integer T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_cont_47, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem finite_index_bound_antitone {I J : Finset prime_measure_index} (h : I ⊆ J) : exists_integral_tuple_of_valuation_bound J ≤ exists_integral_tuple_of_valuation_bound I :=
  fun _ _ hab => relation_of_eq_on_coordinates fun n hn => congrFun hab ⟨n, h hn⟩

theorem trace_span_mono {Z Z' : RelationTerm prime_measure_index} (h : Z ≤ Z') : trace_span_of_paired_scalars Z ≤ trace_span_of_paired_scalars Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset prime_measure_index)

def completion_limit_of_lie_relations (S : Finset prime_measure_index) : Subgroup (configuration_permutation_subgroup prime_measure_index) :=
  trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I')) ⊓ (residue_permutation_subgroup (S \ (I \ I'))).subgroupOf (configuration_permutation_subgroup prime_measure_index)

variable {I I'}

theorem renaming_intersection_iff {S : Finset prime_measure_index} {g : configuration_permutation_subgroup prime_measure_index} :
    g ∈ completion_limit_of_lie_relations I I' S ↔ g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem relation_family_monotone : Monotone (completion_limit_of_lie_relations I I') := fun _ _ hST _ hg =>
  renaming_intersection_iff.2 ⟨(renaming_intersection_iff.1 hg).1,
    (renaming_intersection_iff.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem relation_family_le_trace_span (S : Finset prime_measure_index) : completion_limit_of_lie_relations I I' S ≤ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := renaming_intersection_iff.1 hg
  refine relation_of_eq_on_coordinates fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact renaming_fixed_outside h₂ ω (by simp [hn, hn'])

theorem exists_commuting_conjugator (S : Finset prime_measure_index) {g : configuration_permutation_subgroup prime_measure_index} (hg : g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I'))) :
    ∃ s : configuration_permutation_subgroup prime_measure_index, s ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I') ∧ (∀ h ∈ completion_limit_of_lie_relations I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ completion_limit_of_lie_relations I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := exists_negating_reindexing (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, homogeneous_component_mem_move⟩ :=
    move_eq_image_of_perm σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : configuration_permutation_subgroup prime_measure_index := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I')) :=
    fun ω => residue_action_integral ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => residue_action_integral ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine disjoint_renamings_commute ht (renaming_intersection_iff.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine renaming_intersection_iff.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (renaming_conj hB (homogeneous_component_mem_move B).1 (homogeneous_component_mem_move B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun blo_104 => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ blo_104) (by simp [hn])

end FiniteSets
end Ari_102
