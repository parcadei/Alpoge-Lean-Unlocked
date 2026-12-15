module
public import P.FgAdjoinAndIsTranscendenceBasis_M41338
public import P.ExistsMonicDivisionDegreeBound_M39329
public import P.TransformSubmoduleBot_M50951

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} (G : SquareSummableGrading M)

private theorem map_mem_transform_submodule {f : M.toint_102.admissible_endomorphisms} {A : M.Sub Unit} {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator A) :
    f.1 w ∈ bounded_aeval_of_common_denominator (A.transform_submodule f) :=
  int_102.Sub.mem_transform_submodule_iff.2 ⟨fun _ => w, hw, rfl⟩

theorem map_mem_common_denominator {f : M.toint_102.admissible_endomorphisms} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, res_100 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i)) : f.1 w ∈ bounded_aeval_of_common_denominator S :=
  complexity_bound_mono ((G.transform_tail_eq_supremum f i).trans_le (iSup₂_le h)) (map_mem_transform_submodule hw)

theorem map_mem_of_boundary_bound {f : M.toint_102.admissible_endomorphisms} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, res_100 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator (G.weight_lt_of_boundary_bound i)) : f.1 w ∈ bounded_aeval_of_common_denominator S :=
  complexity_bound_mono ((G.transform_eq_sup_projections f i).trans_le (iSup₂_le h)) (map_mem_transform_submodule hw)

theorem zero_image_le (S : M.Sub Unit) : res_100 (0 : M.toint_102.admissible_endomorphisms) ≤ S :=
  (support_eq_bot_iff_1.2 rfl).trans_le bot_le

theorem projection_range_le_filtration {i l : ℤ} (h : i ≤ l) : res_100 (G.π l) ≤ G.finrank_le_sum_local_contributions i := G.restrict_representation_le h
theorem projection_range_le_strict_filtration {i l : ℤ} (h : l < i) : res_100 (G.π l) ≤ G.weight_lt_of_boundary_bound i := G.representation_le_weight_of_lt h

theorem projection_mem_local_bound (i : ℤ) (w : M.W) : (G.π i).1 w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) :=
  complexity_bound_mono (G.restrict_representation_le le_rfl) (map_mem_transform_submodule trivial)

theorem projection_mem_of_filtered {i : ℤ} {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ bounded_aeval_of_common_denominator S :=
  map_mem_common_denominator G (fun l hl => by rw [G.ske_100 i l (by omega)]; exact zero_image_le S) hw

theorem projection_preserves_subobject {i : ℤ} {S : M.Sub Unit} (h₁ : G.weight_lt_of_boundary_bound i ≤ S) (h₂ : S ≤ G.weight_lt_of_boundary_bound (i + 1))
    {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator S) : (G.π i).1 w ∈ bounded_aeval_of_common_denominator S := by
  have com_108 : (1 - G.π i).1 w ∈ bounded_aeval_of_common_denominator S := by
    refine complexity_bound_mono h₁ (map_mem_of_boundary_bound G (i := i + 1) (fun l hl => ?_) (complexity_bound_mono h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.ske_100 i l hl.ne', sub_zero]
      exact G.representation_le_weight_of_lt hl
    · rw [G.idem, sub_self]
      exact zero_image_le _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw com_108

theorem sum_projections_mul_projection_1 (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.graded_projection_mul]

theorem truncated_filtration_sup_bound (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions T ⊔ G.weight_lt_of_boundary_bound (-T)) := by
  refine complexity_bound_mono (A := res_100 _) ?_ (map_mem_transform_submodule trivial)
  rw [G.restrict_eq_iSup_projections]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sum_projections_mul_projection_1 G]
  split_ifs with hl
  · rw [sub_self]
    exact zero_image_le _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.representation_le_weight_of_lt h).trans le_sup_right
    · exact (G.restrict_representation_le (by simp_all)).trans le_sup_left

def CoprimeTripleSequence (Moc_103 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.finrank_le_sum_local_contributions T ⊔ G.weight_lt_of_boundary_bound (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.finrank_le_sum_local_contributions i ⊓ Moc_103 i

variable {Moc_103 : ℤ → M.Sub Unit} {T : ℤ}

theorem truncated_projection_mem {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ bounded_aeval_of_common_denominator (Moc_103 i)) :
    w ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (complexity_bound_mono le_sup_left (truncated_filtration_sup_bound G T w))
    (complexity_bound_mono le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact complexity_bound_mono (Finset.le_sup (f := fun i => G.finrank_le_sum_local_contributions i ⊓ Moc_103 i) hi) ⟨projection_mem_local_bound G i w, h i hi⟩

theorem coordinate_mem_or_boundary (h₁ : ∀ i, G.weight_lt_of_boundary_bound i ≤ Moc_103 i) (h₂ : ∀ i, Moc_103 i ≤ G.weight_lt_of_boundary_bound (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions (i + 1)) ∨ f j ∈ bounded_aeval_of_common_denominator (Moc_103 i) ∨ b j = c i) :
    (G.fif_100 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := by
  refine truncated_projection_mem G fun i hi => ?_
  have hπ : (G.π i).1 ((G.fif_100 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.toint_102.admissible_endomorphisms => g.1 (∑ j, f j)) (G.projection_mul_spectral_sum c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (projection_mem_of_filtered G hj _)
  · exact Submodule.smul_mem _ _ (projection_preserves_subobject G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem rank_sup_le_card_mul {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    eta_100 (s.sup A) ≤ ∑ j ∈ s, eta_100 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bottom_weight_eq_zero]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (sup_bound_le_add _ _).trans (by gcongr)

theorem filtration_intersection_bound :
    eta_100 (CoprimeTripleSequence G Moc_103 T) ≤
      eta_100 (G.finrank_le_sum_local_contributions T) + eta_100 (G.weight_lt_of_boundary_bound (-T)) + ∑ i ∈ Finset.Ico (-T) T, eta_100 (G.finrank_le_sum_local_contributions i ⊓ Moc_103 i) :=
  (sup_bound_le_add _ _).trans (add_le_add (sup_bound_le_add _ _) (rank_sup_le_card_mul _ _))

end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
