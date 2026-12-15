module

public import P.SmulStepBounds_M47387
public import P.NormKroneckerEqMul_M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace Ari_102
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem Mri_100.compatible_ring_filtrations.compatible_pairs_bounded_sublattice {x x' : Mri_100 L} (h : Mri_100.compatible_ring_filtrations x x') :
    IsBoundedSublattice {S | Mri_100.filtration_pair_compatible_1 x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.compatible_pair_lattice_closure
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace IsBoundedSublattice
variable (h : IsBoundedSublattice 𝒟) (C : Fin_102 Ω L)

@[reducible] def event_measurable_space : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.cell_empty]; exact h.bot,
    by rw [Set.compl_empty, C.cell_univ]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.cell_countable_union fun n => (hE n).1]; exact h.indexed_sup_mem_of_forall_mem fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.cell_iinter fun n => (hE n).1.compl]
       exact h.finite_iinf_mem fun n => (hE n).2.2⟩

theorem measurable_filtration_map {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (exi_145 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.event_measurable_space C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.event_measurable_space C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.cell_countable_union (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.indexed_sup_mem_of_forall_mem fun n => exi_145 _

include h in
theorem cell_preimage_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (exi_145 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.event_measurable_space C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.event_measurable_space C) _ g).2 fun i =>
      h.measurable_filtration_map C (measurable_pi_iff.1 hg i) (up i) (exi_145 i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end IsBoundedSublattice

end Ari_102
