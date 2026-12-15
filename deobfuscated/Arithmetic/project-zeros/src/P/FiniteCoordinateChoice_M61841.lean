module
public import P.SmoothHomogeneousPresentation_M15920
public import P.ExistsSiegelUniformizationExtension_M85948

@[expose] public section

noncomputable section
open MeasureTheory
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FiniteUnionMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125 com_125.Field

theorem finite_coordinate_choice {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, mem_of_coordinate_extension D (q z) → Θ z → mem_of_coordinate_extension D (q' z))
    (hf : ∀ z (X : characteristic_locus → mem_of_coordinate_extension D (q z)) (W : characteristic_locus → Θ z) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ),
      siegel_uniformization_1 (exi_114 (exi_114 X W) V) → siegel_uniformization_1 (exi_114 (fun o => f z (X o) (W o)) V))
    (X : ∀ z, characteristic_locus → mem_of_coordinate_extension D (q z)) (hX : siegel_uniformization_1 (fun o z => X z o)) :
    ∃ W : ∀ z, characteristic_locus → Θ z, siegel_uniformization_1 (fun o z => (X z o, W z o)) ∧ siegel_uniformization_1 (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨CompatibleLieCongruences, h_loc_18103⟩ := LocalMeasures.exists_siegel_uniformization_extension (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, mem_of_coordinate_extension D (q z)) × (∀ z, Θ z) ≃ ∀ z, mem_of_coordinate_extension D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_le_2645 : siegel_uniformization_1 (fun o z => (X z o, CompatibleLieCongruences o z)) := siegel_uniformization_comp_equiv h_loc_18103 e
  refine ⟨fun z o => CompatibleLieCongruences o z, h_le_2645, ?_⟩
  have hE : ∀ z, siegel_uniformization_1 (fun o => (X z o, CompatibleLieCongruences o z)) := (joint_iff_marginals_and_independence.mp h_le_2645).1
  have h_loc_19390 : ∀ z, padic_coefficient_condition (fun p : mem_of_coordinate_extension D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : siegel_uniformization_1 (exi_114 (exi_114 (X z) (fun o => CompatibleLieCongruences o z)) (fun _ : characteristic_locus => ())) :=
      siegel_uniformization_comp_equiv (hE z) (Equiv.prodPUnit _).symm
    have h2 := siegel_uniformization_fst_of_prod_1 (hf z (X z) (fun o => CompatibleLieCongruences o z) (fun _ : characteristic_locus => ()) h1)
    have h3 := h2.2 c
    have h4 := uniform_event_pullback_eq (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : complex_function_condition_2.thi_100 (fun p : mem_of_coordinate_extension D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (mem_of_coordinate_extension D (q' z)) := h4.symm.trans h3
    simp only [complex_function_condition_2.thi_100] at h5
    have hΓ : (0 : ℝ) < Fintype.card (mem_of_coordinate_extension D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (mem_of_coordinate_extension D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have abv_100 : ((Finset.univ.filter fun p : mem_of_coordinate_extension D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (mem_of_coordinate_extension D (q' z)) = Fintype.card (mem_of_coordinate_extension D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast abv_100
  have hG : padic_coefficient_condition (fun p : (∀ z, mem_of_coordinate_extension D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, mem_of_coordinate_extension D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : mem_of_coordinate_extension D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => mem_of_coordinate_extension D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => h_loc_19390 z (c z)
  exact siegel_uniformization_1.comp h_le_2645 hG

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FiniteUnionMeasure

end
