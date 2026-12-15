module

public import P.SmulStepBounds_M47387
public import P.NormKroneckerEqMul_M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace Ari_102
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem Mri_100.compatible_ring_filtrations.compatible_pairs_bounded_sublattice {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x') : IsBoundedSublattice {S | Mri_100.filtration_pair_compatible_1 x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.compatible_pair_lattice_closure
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace IsBoundedSublattice
variable (h : IsBoundedSublattice 𝒟) (C : Fin_102 Ω L)

@[reducible] def event_measurable_space : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cell_empty ▸ h.bot, by rw [Set.compl_empty, C.cell_univ]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell_countable_union fun i => (hE i).1]
      exact h.indexed_sup_mem_of_forall_mem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cell_iinter fun i => (hE i).1.compl]
      exact h.finite_iinf_mem fun i => (hE i).2.2

theorem measurable_filtration_map {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (exi_145 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.event_measurable_space C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.event_measurable_space C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cell_countable_union fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.indexed_sup_mem_of_forall_mem fun n => exi_145 _

include h in
theorem cell_preimage_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (exi_145 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have mea_102 : Measurable[h.event_measurable_space C] g := @Measurable.of_eval _ _ _ (h.event_measurable_space C) _ g fun i =>
    h.measurable_filtration_map C ((measurable_pi_apply i).comp hg) (up i) (exi_145 i)
  exact (mea_102 hF).2.1
end IsBoundedSublattice

end Ari_102
