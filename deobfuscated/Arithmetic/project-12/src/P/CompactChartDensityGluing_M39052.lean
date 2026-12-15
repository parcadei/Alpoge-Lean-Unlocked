module

public import P.RelNeTopOfGenericFiberwise_M88228

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.CommensurableSublatticeFamily.OrderedFamilyIso
open int_102 int_102.Sub weighted_tuple_condition
universe u
variable {R : Type} [CommRing R] {N N' : CommensurableSublatticeFamily.{u} R} (e : N.OrderedFamilyIso N') {ι κ : Type} [Fintype ι] [Fintype κ]

def SubspaceCorrespondence (A : N.toint_102.Sub ι) (A' : N'.toint_102.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem subspace_correspondence_at_level (φ : ℝ) : e.SubspaceCorrespondence (N.sublattice_at_level φ ι) (N'.sublattice_at_level φ ι) :=
  ⟨sublattice_at_level_mem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).trans (by rw [e.o]))⟩

theorem subspace_correspondence_pow : e.SubspaceCorrespondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.mem_valuation_subring_of_is_integral_2 ι, congrArg Subtype.val (e.o ι)⟩

namespace SubspaceCorrespondence
variable {e} {A B : N.toint_102.Sub ι} {A' B' : N'.toint_102.Sub ι} {C : N.toint_102.Sub κ} {C' : N'.toint_102.Sub κ}

theorem pow_mul_mem_of_span_mul_le (h : e.SubspaceCorrespondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem plane_interpolation_bound (h : e.SubspaceCorrespondence A A') (h' : e.SubspaceCorrespondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem compact_chart_density_gluing (hA : e.SubspaceCorrespondence A A') : N'.compact_chart_density_gluing A' = N.compact_chart_density_gluing A := by
  rw [CommensurableSublatticeFamily.compact_chart_density_gluing, CommensurableSublatticeFamily.compact_chart_density_gluing, hA.rel e.subspace_correspondence_pow, e.subspace_correspondence_pow.rel hA]

theorem mono (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.ree_100 h))

theorem ana_100 (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') : e.SubspaceCorrespondence (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem subspace_correspondence_inf_matrix (t : Matrix κ ι R) (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') :
    e.SubspaceCorrespondence (A ⊓ C.exi_108 t) (A' ⊓ C'.exi_108 t) :=
  ⟨N.inf_matrix_preimage t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.subspace_correspondence_inf_matrix t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem sum_index_submodule (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') : e.SubspaceCorrespondence (A.sum_index_submodule C) (A'.sum_index_submodule C') :=
  ⟨N.sum_index_mem _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.sum_index_submodule ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : matrix_row_condition t) (hA : e.SubspaceCorrespondence A A') : e.SubspaceCorrespondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := matrix_row_condition_iff_right_inverse.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem subspace_correspondence_map_sup (t : Matrix κ ι R) (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') :
    e.SubspaceCorrespondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [map_sum_index_from_cols, Sub.map_one_1] using (hA.sum_index_submodule hC).map (row_condition_from_cols_identity t)

theorem comparison_sup_specialization (v : Matrix ι κ R) {U : κ → N.toint_102.Sub Unit} {U' : κ → N'.toint_102.Sub Unit}
    (hU : ∀ i, e.SubspaceCorrespondence (U i) (U' i)) (hA : e.SubspaceCorrespondence A A') : e.SubspaceCorrespondence (is_unit_of_specialized_block_matrix v U ⊔ A) (is_unit_of_specialized_block_matrix v U' ⊔ A') := by
  classical
  unfold is_unit_of_specialized_block_matrix
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).subspace_correspondence_map_sup _ ih

theorem shift (s : ℝ) (hA : e.SubspaceCorrespondence A A') :
    e.SubspaceCorrespondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.pow_mul_mem_of_span_mul_le⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toint_102.Sub Unit} {U' : T → N'.toint_102.Sub Unit} (hU : ∀ a, e.SubspaceCorrespondence (U a) (U' a))
    (x : MatrixExpression R T ι) : e.SubspaceCorrespondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | sum_index_submodule _ _ h h' => exact h.sum_index_submodule h'
  | map _ ht _ h => exact h.map ht
  | presentation_condition_combine t _ _ h h' => exact h.subspace_correspondence_inf_matrix t h'
end SubspaceCorrespondence

theorem gen {T : Type} {U : T → N.toint_102.Sub Unit} {U' : T → N'.toint_102.Sub Unit} (hU : ∀ a, e.SubspaceCorrespondence (U a) (U' a))
    (h : N.GeneralPosition_1 U) : N'.GeneralPosition_1 U' := by
  refine ⟨fun a => (hU a).pow_mul_mem_of_span_mul_le, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.SubspaceCorrespondence S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (SubspaceCorrespondence.eval hU x), (SubspaceCorrespondence.eval hU x).rel hS]⟩

end Ari_102.CommensurableSublatticeFamily.OrderedFamilyIso
