module

public import P.ResidueDerivationData_M44821
public import P.ParameterConditionOfLoc_M13953

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_coordinate_height_bound {h : MaskedCoefficientBounds L} {extension_set_of_finset : ℝ} {m0 : ℕ} (hL : EquivariantRadialContraction h extension_set_of_finset m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (log_height_rat_cast_le_1 : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, isi_100 (exi_148 (ℓ i).1) ≤ o ∧ isi_100 (exi_148 (ℓ i).2) ≤ o) :
    ∃ (galois_coordinate_eq : ι → h.W.M.F × h.W.M.F) (I₀ : Finset prime_measure_index), ∀ i,
      (supported_on_variables I₀ (galois_coordinate_eq i).1 ∧ supported_on_variables I₀ (galois_coordinate_eq i).2) ∧
      (h.IsRat (galois_coordinate_eq i).1 (extension_set_of_finset * R) (B + extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
        h.IsRat (galois_coordinate_eq i).2 (extension_set_of_finset * R) (B + extension_set_of_finset * R * Real.log (2 * R / δ))) ∧
      (dist (galois_coordinate_eq i).1 (ℓ i).1 ≤ extension_set_of_finset * o + δ ∧ dist (galois_coordinate_eq i).2 (ℓ i).2 ≤ extension_set_of_finset * o + δ) ∧
      (isi_100 (exi_148 (galois_coordinate_eq i).1) ≤ δ ∧ isi_100 (exi_148 (galois_coordinate_eq i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ extension_set_of_finset := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → isi_100 (exi_148 y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset prime_measure_index), supported_on_variables I y' ∧
        h.IsRat y' (extension_set_of_finset * R) (B + extension_set_of_finset * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ extension_set_of_finset * o + δ ∧ isi_100 (exi_148 y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.type_a_weight_parity_condition.parameter_condition_of_loc hy.fin
    obtain ⟨y', J, -, blo_104, hr, hd, hp, -⟩ := hL.extension_set_bound y R B δ I ∅ hy hI hR hδ hδ1
    have hm : extension_set_of_finset * isi_100 (exi_148 y) ≤ extension_set_of_finset * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, blo_104, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (log_height_rat_cast_le_1 i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (log_height_rat_cast_le_1 i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end ExtendedRiemannHypothesis_1.Sub_100
