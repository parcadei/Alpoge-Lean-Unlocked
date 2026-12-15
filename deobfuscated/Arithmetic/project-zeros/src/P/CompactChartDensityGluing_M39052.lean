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
  ⟨sublattice_at_level_mem φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem subspace_correspondence_pow : e.SubspaceCorrespondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.mem_valuation_subring_of_is_integral_2 ι, congrArg Subtype.val (e.o ι)⟩

namespace SubspaceCorrespondence
variable {e} {A B : N.toint_102.Sub ι} {A' B' : N'.toint_102.Sub ι} {C : N.toint_102.Sub κ} {C' : N'.toint_102.Sub κ}

theorem pow_mul_mem_of_span_mul_le (h : e.SubspaceCorrespondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem plane_interpolation_bound (h : e.SubspaceCorrespondence A A') (h' : e.SubspaceCorrespondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem compact_chart_density_gluing (hA : e.SubspaceCorrespondence A A') : N'.compact_chart_density_gluing A' = N.compact_chart_density_gluing A := by
  simp only [CommensurableSublatticeFamily.compact_chart_density_gluing, hA.rel (subspace_correspondence_pow e), (subspace_correspondence_pow e).rel hA]
theorem mono (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem ana_100 (hA : e.SubspaceCorrespondence A A') (hB : e.SubspaceCorrespondence B B') : e.SubspaceCorrespondence (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem subspace_correspondence_inf_matrix (t : Matrix κ ι R) (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') :
    e.SubspaceCorrespondence (A ⊓ C.exi_108 t) (A' ⊓ C'.exi_108 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.subspace_correspondence_inf_matrix t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem sum_index_submodule (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') : e.SubspaceCorrespondence (A.sum_index_submodule C) (A'.sum_index_submodule C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.sum_index_submodule ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : matrix_row_condition t) (hA : e.SubspaceCorrespondence A A') : e.SubspaceCorrespondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (matrix_row_condition_iff_right_inverse.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem subspace_correspondence_map_sup (t : Matrix κ ι R) (hA : e.SubspaceCorrespondence A A') (hC : e.SubspaceCorrespondence C C') :
    e.SubspaceCorrespondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : int_102.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.sum_index_submodule Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [sum_index_submodule_eq_sup, int_102.Sub.subspace_correspondence_map_sup, int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (row_condition_from_cols_identity t) (sum_index_submodule hA hC)

theorem comparison_sup_specialization (v : Matrix ι κ R) {U : κ → N.toint_102.Sub Unit} {U' : κ → N'.toint_102.Sub Unit}
    (hU : ∀ i, e.SubspaceCorrespondence (U i) (U' i)) (hA : e.SubspaceCorrespondence A A') : e.SubspaceCorrespondence (is_unit_of_specialized_block_matrix v U ⊔ A) (is_unit_of_specialized_block_matrix v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.toint_102.Sub ι} {B' : N'.toint_102.Sub ι}, e.SubspaceCorrespondence B B' →
      e.SubspaceCorrespondence (s.sup (fun i => homogeneous_gradient_estimate (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => homogeneous_gradient_estimate (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact subspace_correspondence_map_sup _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.SubspaceCorrespondence A A') :
    e.SubspaceCorrespondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.pow_mul_mem_of_span_mul_le⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toint_102.Sub Unit} {U' : T → N'.toint_102.Sub Unit}
    (hU : ∀ a, e.SubspaceCorrespondence (U a) (U' a)) (x : MatrixExpression R T ι) : e.SubspaceCorrespondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | sum_index_submodule x x' ih ih' => exact ih.sum_index_submodule ih'
  | map t ht x ih => exact ih.map ht
  | presentation_condition_combine t x x' ih ih' => exact ih.subspace_correspondence_inf_matrix t ih'
end SubspaceCorrespondence

theorem gen {T : Type} {U : T → N.toint_102.Sub Unit} {U' : T → N'.toint_102.Sub Unit}
    (hU : ∀ a, e.SubspaceCorrespondence (U a) (U' a)) (h : N.GeneralPosition_1 U) : N'.GeneralPosition_1 U' := by
  refine ⟨fun a => (hU a).pow_mul_mem_of_span_mul_le, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.SubspaceCorrespondence A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (SubspaceCorrespondence.eval hU x), (SubspaceCorrespondence.eval hU x).rel hA]⟩

end Ari_102.CommensurableSublatticeFamily.OrderedFamilyIso
