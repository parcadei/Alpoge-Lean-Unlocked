module

public import P.LocalSqErrorCutoffEstimate_M39656
public import P.RepresentsUltralimitScalarAction_M58294
public import P.UniformTestBounds_M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (e : weighted_atlas_transform.CoreHypotheses M) {S T : M.Sub Unit}

def mem_adjoin_iff_exists_preimage (e : weighted_atlas_transform.CoreHypotheses M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem transform_finset_sup_le (u : M.toint_102.admissible_endomorphisms) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).transform_submodule u ≤ T) : int_102.Sub.transform_submodule u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.transform_submodule u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem bounded_lie_equations : ∃ π : ℤ → M.toint_102.admissible_endomorphisms,
    (∀ m (S : M.Sub Unit), S ⊓ local_sq_error_cutoff_estimate e m ≤ S.transform_submodule (π m)) ∧
    (∀ m (S : M.Sub Unit), S.transform_submodule (π m) ≤ local_sq_error_cutoff_estimate e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ local_sq_error_cutoff_estimate e m → S.transform_submodule (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ local_sq_error_cutoff_estimate e m' → S.transform_submodule (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (mem_adjoin_iff_exists_preimage e).sup fun m => S.transform_submodule (π m)) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 e.z e.z' S ↔ ∀ m, S.transform_submodule (π m) ≤ S := by
  obtain ⟨π, idem, ske_100, sum, im, -, -, the_104⟩ := e.exists_orthogonal_filtration_projections
  have fix : ∀ m, ∀ x ∈ (local_sq_error_cutoff_estimate e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [local_sq_error_cutoff_estimate, ← im] at hx
    obtain ⟨y, -, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, the_104⟩
  · rw [local_sq_error_cutoff_estimate, ← im]
    exact int_102.Sub.transform_submodule_mono _ le_top
  · obtain ⟨x, hx, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (ske_100 m m' ne)) (x i)
  · have : x = ∑ m ∈ mem_adjoin_iff_exists_preimage e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [mem_adjoin_iff_exists_preimage] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.transform_submodule (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem eq_sup_inf_cutoff (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) : S = (mem_adjoin_iff_exists_preimage e).sup fun m => S ⊓ local_sq_error_cutoff_estimate e m := by
  obtain ⟨π, -, im, -, -, sum, the_104⟩ := bounded_lie_equations e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((the_104 S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section ParameterFamilyControl
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ local_sq_error_cutoff_estimate e m)
include hA
theorem sup_inf_cutoff (m : ℤ) : s.sup A ⊓ local_sq_error_cutoff_estimate e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, ske_100, -, -⟩ := bounded_lie_equations e
  refine le_antisymm ((le m _).trans (transform_finset_sup_le _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (ske_100 m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem filtration_compatible_piece (m : ℤ) : Mri_100.filtration_pair_compatible_1 e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, ske_100, -, the_104⟩ := bounded_lie_equations e
  refine (the_104 _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (ske_100 m' m _ ne (hA m)).trans bot_le]

theorem filtration_compatible_finset_sup : Mri_100.filtration_pair_compatible_1 e.z e.z' (s.sup A) :=
  e.adj_100.filtration_pair_compatible_finset_sup s fun m _ => filtration_compatible_piece hA m

theorem val_finset_sup_eq_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact CompleteValuedLattice.val_bot
  | insert m s hm ih =>
    have h := Con_101.sym_101 (A m) (s.sup A)
    have geometric_reduction_of_scalar_tower : A m ⊓ s.sup A = ⊥ := by
      have := sup_inf_cutoff s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [geometric_reduction_of_scalar_tower, CompleteValuedLattice.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end ParameterFamilyControl

theorem core_sup_eq_top (e : weighted_atlas_transform.CoreHypotheses M) : (mem_adjoin_iff_exists_preimage e).sup (local_sq_error_cutoff_estimate e) = ⊤ := by
  simpa using (eq_sup_inf_cutoff e.adj_100.filtration_pair_compatible_top).symm

theorem cutoff_eq_bot_of_not_mem {m : ℤ} (hm : m ∉ mem_adjoin_iff_exists_preimage e) : local_sq_error_cutoff_estimate e m = ⊥ := by
  have := sup_inf_cutoff (mem_adjoin_iff_exists_preimage e) (fun _ => le_rfl : ∀ m, local_sq_error_cutoff_estimate e m ≤ local_sq_error_cutoff_estimate e m) m
  rwa [core_sup_eq_top, top_inf_eq, ite_eq_right hm] at this

theorem valuation_cutoff_decomposition (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) : val S = ∑ m ∈ mem_adjoin_iff_exists_preimage e, val (S ⊓ local_sq_error_cutoff_estimate e m) := by
  rw [← val_finset_sup_eq_sum _ fun m => inf_le_right, ← eq_sup_inf_cutoff hS]

theorem eq_of_inf_cutoffs_eq (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) (hT : Mri_100.filtration_pair_compatible_1 e.z e.z' T)
    (h : ∀ m ∈ mem_adjoin_iff_exists_preimage e, S ⊓ local_sq_error_cutoff_estimate e m = T ⊓ local_sq_error_cutoff_estimate e m) : S = T := by
  rw [eq_sup_inf_cutoff hS, eq_sup_inf_cutoff hT]
  exact Finset.sup_congr rfl h

def com_108 (e : weighted_atlas_transform.CoreHypotheses M) (m : ℤ) : M.Sub Unit := ((mem_adjoin_iff_exists_preimage e).erase m).sup (local_sq_error_cutoff_estimate e)

theorem cutoff_inf_comap_eq_bot (e : weighted_atlas_transform.CoreHypotheses M) (m : ℤ) : local_sq_error_cutoff_estimate e m ⊓ com_108 e m = ⊥ := by
  rw [inf_comm, com_108, sup_inf_cutoff _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem submodule_eq_sup_cutoff_parts (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) (m : ℤ) : S = (S ⊓ local_sq_error_cutoff_estimate e m) ⊔ (S ⊓ com_108 e m) := by
  refine le_antisymm ((eq_sup_inf_cutoff hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem cutoff_pair_compatible {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' e.z) (hz' : Mri_100.weighted_witt_matrix_condition n n' e.z') (m : ℤ) :
    Mri_100.filtration_pair_compatible_1 n n' (local_sq_error_cutoff_estimate e m) := (h.filtration_compatible_sup_inf (hz _) (hz' _)).2

theorem filtration_pair_compatible_comap {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' e.z) (hz' : Mri_100.weighted_witt_matrix_condition n n' e.z') (m : ℤ) :
    Mri_100.filtration_pair_compatible_1 n n' (com_108 e m) := h.filtration_pair_compatible_finset_sup _ fun m' _ => cutoff_pair_compatible h hz hz' m'

theorem residual_pairing_cutoff_estimate (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) {x : M.F} (hx : Mri_100.weighted_witt_matrix_condition e.z e.z' x) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x = ∑ m ∈ mem_adjoin_iff_exists_preimage e, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ local_sq_error_cutoff_estimate e m)) x := by
  simp only [Mri_100.step_pairing_eq_integral]
  rw [← integral_finsetSum _ fun m _ => Mri_100.integrable_meet_step_sub _ x]
  congr 1
  ext a
  rw [valuation_cutoff_decomposition (e.adj_100.filtration_compatible_sup_inf hS (hx a)).2, valuation_cutoff_decomposition hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem residual_bilinear_form_identity {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) y := by
  simp only [Mri_100.step_pairing_eq_integral, inf_comm S, h]

end Ari_102.PrimeLocalAnalysis
