module

public import P.FiniteRankMeasure_M03434
public import P.TenVariableDegreeInduction_M84607
public import P.ExistsSurjectiveOrderRepresentation_M93497
import P.ExistsRationalShiftDiagonal_M68011

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_1 (A B C : M.toint_102.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  exact MatrixSubspaces_1.rel_triangle_1 M A B C
theorem rel_inf_le_2 (A B C : M.toint_102.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  exact MatrixSubspaces_1.rel_inf_le_2 M A B C
theorem rel_finset_sup_le_integral (A B C : M.toint_102.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  exact MatrixSubspaces_1.rel_finset_sup_le_integral M A B C
theorem rel_map_le (t : Matrix κ ι R) (A B : M.toint_102.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  exact MatrixSubspaces_1.rel_map_le M t A B
theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toint_102.Sub κ) :
    M.rel (A.exi_108 t) (B.exi_108 t) ≤ M.rel A B := by
  exact MatrixSubspaces_1.rel_comap_le M t A B
end RelativeSubmoduleMeasure
namespace RelativeSubmoduleMeasure
variable {R : Type} [CommRing R]
theorem exists_complete_strict_rank_quotient (M : RelativeSubmoduleMeasure.{u} R) (h : M.MonotoneChainCompleteness) : ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  exact MatrixSubspaces_1.exists_complete_strict_rank_quotient M h
def _root_.Ari_102.int_102.Hom.point_set_condition {M : int_102.{u} R} {N : RelativeSubmoduleMeasure.{u} R} (φ : M.Hom N.toint_102) : Prop :=
  ∀ ι [Fintype ι] (B : N.toint_102.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem MonotoneChainCompleteness.exists_ultralimit_functional {M : RelativeSubmoduleMeasure.{u} R} (h : M.MonotoneChainCompleteness) {ι : Type} [Fintype ι]
    (A : ℕ → M.toint_102.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := MatrixSubspaces_1.exists_ultralimit_functional h (MatrixSubspaces_1.cauchy_sequence_criterion.2 hA)
  exact ⟨B, MatrixSubspaces_1.tendsto_iff_rel_sum_tendsto_zero.1 hB⟩
theorem monotone_chain_complete_of_tendsto_zero {M : RelativeSubmoduleMeasure.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toint_102.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.MonotoneChainCompleteness := by
  refine MatrixSubspaces_1.monotone_chain_complete_of_tendsto_zero fun ι _ A hA => ?_
  obtain ⟨B, hB⟩ := h ι A (MatrixSubspaces_1.cauchy_sequence_criterion.1 hA)
  exact ⟨B, MatrixSubspaces_1.tendsto_iff_rel_sum_tendsto_zero.2 hB⟩
theorem _root_.Ari_102.int_102.Hom.point_set_condition.exists_countable_compatible_extension {M : int_102.{u} R} {N P : CompleteStrictRank.{u} R} {φ : M.Hom N.toint_102}
    (hφ : int_102.Hom.point_set_condition (N := N.toRelativeSubmoduleMeasure) φ) (ψ : M.Hom P.toint_102) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toint_102.Hom P.toint_102, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  refine MatrixSubspaces_1.formally_etale_derivation_extension (fun ι _ B ε hε => ?_) h
  obtain ⟨A, hA⟩ := hφ ι B ε hε
  exact ⟨A, by rwa [MatrixSubspaces_1.edist_eq_rel_add_rel]⟩
theorem relative_measure_image_sup (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.toint_102.admissible_endomorphisms)
    (A : M.toint_102.Sub ι) (B : M.toint_102.Sub κ) : M.rel (A.matrix_image_submodule t ⊔ B) B = M.rel A (B.transform_submodule_1 t) := by
  rw [MatrixSubspaces_1.rel_sup_right_1, MatrixSubspaces_1.rel_matrix_image_eq_rel_preimage]
theorem relative_measure_map_sup (M : RelativeSubmoduleMeasure.{u} R) {ι : Type} [Fintype ι] (f : M.toint_102.admissible_endomorphisms)
    (A B : M.toint_102.Sub ι) :
    M.rel (A.transform_submodule f ⊔ B) B = M.rel A (B.transform_submodule_2 f) := by
  rw [MatrixSubspaces_1.rel_sup_right_1, MatrixSubspaces_1.rel_transform_eq_rel_pullback]
theorem rel_product_eq_sum (M : RelativeSubmoduleMeasure.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toint_102.Sub ι) :
    M.rel (int_102.Sub.wei_100 A) (int_102.Sub.wei_100 B) = ∑ j, M.rel (A j) (B j) := by
  exact MatrixSubspaces_1.rel_product_eq_sum M A B
theorem relation_replicate_eq_card_mul (M : RelativeSubmoduleMeasure.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toint_102.Sub κ) :
    M.rel (A.exists_complementary_rank_minor ι) (B.exists_complementary_rank_minor ι) = Fintype.card ι * M.rel A B := by
  exact MatrixSubspaces_1.relation_replicate_eq_card_mul M A B
theorem strict_rank_hom_point_condition (M : RelativeSubmoduleMeasure.{u} R) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102), int_102.Hom.point_set_condition (N := N.toRelativeSubmoduleMeasure) φ ∧
      ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hd, hr⟩ := MatrixSubspaces_1.exists_spanning_matrix_decomposition M
  refine ⟨N, φ, fun ι _ B ε hε => ?_, hr⟩
  obtain ⟨A, hA⟩ := hd ι B ε hε
  exact ⟨A, by rwa [MatrixSubspaces_1.edist_eq_rel_add_rel] at hA⟩
theorem exists_spanning_matrix_decomposition (M : RelativeSubmoduleMeasure.{u} R) : ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, -, hr⟩ := strict_rank_hom_point_condition M
  exact ⟨N, φ, hr⟩
end RelativeSubmoduleMeasure

end Ari_102
