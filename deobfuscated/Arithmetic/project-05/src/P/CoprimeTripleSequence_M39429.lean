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

theorem map_mem_common_denominator {f : M.toint_102.admissible_endomorphisms} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, res_100 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i)) : f.1 w ∈ bounded_aeval_of_common_denominator S :=
  (G.transform_tail_eq_supremum f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem map_mem_of_boundary_bound {f : M.toint_102.admissible_endomorphisms} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, res_100 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ bounded_aeval_of_common_denominator (G.weight_lt_of_boundary_bound i)) : f.1 w ∈ bounded_aeval_of_common_denominator S :=
  (G.transform_eq_sup_projections f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem zero_image_le (S : M.Sub Unit) : res_100 (0 : M.toint_102.admissible_endomorphisms) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem projection_range_le_filtration {i l : ℤ} (h : i ≤ l) : res_100 (G.π l) ≤ G.finrank_le_sum_local_contributions i := le_iSup₂ (f := fun l (_ : l ≥ i) => res_100 (G.π l)) l h
theorem projection_range_le_strict_filtration {i l : ℤ} (h : l < i) : res_100 (G.π l) ≤ G.weight_lt_of_boundary_bound i := le_iSup₂ (f := fun l (_ : l < i) => res_100 (G.π l)) l h

theorem projection_mem_local_bound (i : ℤ) (w : M.W) : (G.π i).1 w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions i) := projection_range_le_filtration G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem projection_mem_of_filtered {i : ℤ} {w : M.W} (hw : w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ bounded_aeval_of_common_denominator S :=
  map_mem_common_denominator G (fun l hl => by rw [G.ske_100 i l (by omega)]; exact zero_image_le S) hw

theorem projection_preserves_subobject {i : ℤ} {S : M.Sub Unit} (h₁ : G.weight_lt_of_boundary_bound i ≤ S) (h₂ : S ≤ G.weight_lt_of_boundary_bound (i + 1)) {w : M.W}
    (hw : w ∈ bounded_aeval_of_common_denominator S) : (G.π i).1 w ∈ bounded_aeval_of_common_denominator S := by
  have : (1 - G.π i).1 w ∈ bounded_aeval_of_common_denominator S := map_mem_of_boundary_bound G (fun l hl => by
    rcases eq_or_ne i l with rfl | eva_108
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact zero_image_le S
    · rw [sub_mul, one_mul, G.ske_100 i l eva_108, sub_zero]; exact (projection_range_le_strict_filtration G (by omega)).trans h₁) (complexity_bound_mono h₂ hw)
  simpa using sub_mem hw this

theorem sum_projections_mul_projection_1 (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.ske_100 i l h

theorem truncated_filtration_sup_bound (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions T ⊔ G.weight_lt_of_boundary_bound (-T)) := by
  have : (fun _ => w) ∈ (G.finrank_le_sum_local_contributions T ⊔ G.weight_lt_of_boundary_bound T).1 := by rw [(G.is_compl_step_of_mass_zero T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, wed_100, h⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (map_mem_common_denominator G (fun l hl => ?_) (mem_iff_eval_unit_mem.1 hu))
    (map_mem_of_boundary_bound G (fun l hl => ?_) (mem_iff_eval_unit_mem.1 wed_100))
  · rw [sub_mul, one_mul, sum_projections_mul_projection_1, ite_eq_right (by simp; omega), sub_zero]
    exact (projection_range_le_filtration G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_projections_mul_projection_1]
    split_ifs with h
    · rw [sub_self]; exact zero_image_le _
    · rw [sub_zero]
      exact (projection_range_le_strict_filtration G (by simp at h; omega)).trans le_sup_right

def CoprimeTripleSequence (Moc_103 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.finrank_le_sum_local_contributions T ⊔ G.weight_lt_of_boundary_bound (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.finrank_le_sum_local_contributions i ⊓ Moc_103 i

variable {Moc_103 : ℤ → M.Sub Unit} {T : ℤ}

theorem truncated_projection_mem {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ bounded_aeval_of_common_denominator (Moc_103 i)) : w ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := complexity_bound_mono le_sup_left (truncated_filtration_sup_bound G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := sum_mem fun i hi =>
    complexity_bound_mono ((Finset.le_sup (f := fun i => G.finrank_le_sum_local_contributions i ⊓ Moc_103 i) hi).trans le_sup_right) ⟨projection_mem_local_bound G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem coordinate_mem_or_boundary (h₁ : ∀ i, G.weight_lt_of_boundary_bound i ≤ Moc_103 i) (h₂ : ∀ i, Moc_103 i ≤ G.weight_lt_of_boundary_bound (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ bounded_aeval_of_common_denominator (G.finrank_le_sum_local_contributions (i + 1)) ∨ f j ∈ bounded_aeval_of_common_denominator (Moc_103 i) ∨ b j = c i) :
    (G.fif_100 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ bounded_aeval_of_common_denominator (CoprimeTripleSequence G Moc_103 T) := by
  refine truncated_projection_mem G fun i hi => ?_
  have e : (G.π i).1 ((G.fif_100 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.projection_mul_spectral_sum c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (projection_mem_of_filtered G hj _)
  · exact Submodule.smul_mem _ _ (projection_preserves_subobject G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem rank_sup_le_card_mul {J : Type} (s : Finset J) (A : J → M.Sub Unit) : eta_100 (s.sup A) ≤ ∑ j ∈ s, eta_100 (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact bottom_weight_eq_zero.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (sup_bound_le_add _ _).trans (add_le_add le_rfl ih)

theorem filtration_intersection_bound : eta_100 (CoprimeTripleSequence G Moc_103 T) ≤ eta_100 (G.finrank_le_sum_local_contributions T) + eta_100 (G.weight_lt_of_boundary_bound (-T)) + ∑ i ∈ Finset.Ico (-T) T, eta_100 (G.finrank_le_sum_local_contributions i ⊓ Moc_103 i) :=
  (sup_bound_le_add _ _).trans (add_le_add (sup_bound_le_add _ _) (rank_sup_le_card_mul _ _))

end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
