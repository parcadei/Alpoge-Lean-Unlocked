module

public import P.LocalSqErrorCutoffEstimate_M39656
public import P.RepresentsUltralimitScalarAction_M58294
public import P.UniformTestBounds_M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (e : weighted_atlas_transform.CoreHypotheses M) {S T : M.Sub Unit}

def mem_adjoin_iff_exists_preimage (e : weighted_atlas_transform.CoreHypotheses M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem transform_finset_sup_le (u : M.toint_102.admissible_endomorphisms) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).transform_submodule u ≤ T) : int_102.Sub.transform_submodule u (s.sup A) ≤ T :=
  (int_102.Sub.transform_submodule_galois_connection u).l_le (Finset.sup_le fun m hm => (int_102.Sub.transform_submodule_galois_connection u).le_u (h m hm))

private theorem exists_base_coordinates_of_galois_stable_line {f : M.toint_102.admissible_endomorphisms} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (int_102.Sub.transform_submodule f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem bounded_lie_equations : ∃ π : ℤ → M.toint_102.admissible_endomorphisms,
    (∀ m (S : M.Sub Unit), S ⊓ local_sq_error_cutoff_estimate e m ≤ S.transform_submodule (π m)) ∧
    (∀ m (S : M.Sub Unit), S.transform_submodule (π m) ≤ local_sq_error_cutoff_estimate e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ local_sq_error_cutoff_estimate e m → S.transform_submodule (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ local_sq_error_cutoff_estimate e m' → S.transform_submodule (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (mem_adjoin_iff_exists_preimage e).sup fun m => S.transform_submodule (π m)) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 e.z e.z' S ↔ ∀ m, S.transform_submodule (π m) ≤ S := by
  obtain ⟨π, idem, ske_100, sum, prime_degree_bounds_map_cast_int_matrix, -, -, the_104⟩ := e.exists_orthogonal_filtration_projections
  have h_loc_12957 : ∀ m, int_102.Sub.transform_submodule (π m) ⊤ = local_sq_error_cutoff_estimate e m := prime_degree_bounds_map_cast_int_matrix
  have mem : ∀ m x, x ∈ (local_sq_error_cutoff_estimate e m).1 → x ∈ (int_102.Sub.transform_submodule (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [h_loc_12957]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, exists_base_coordinates_of_galois_stable_line (idem m) (mem m x hx.2)⟩,
    fun m S => (int_102.Sub.transform_submodule_mono _ le_top).trans (h_loc_12957 m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, the_104⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [exists_base_coordinates_of_galois_stable_line (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine int_102.Sub.mem_bot_of_empty_variables.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (ske_100 m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.transform_submodule (∑ m ∈ s, π m) ≤ s.sup fun m => S.transform_submodule (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [int_102.Sub.transform_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (int_102.Sub.transform_add_le_sup _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ mem_adjoin_iff_exists_preimage e, π m = 1 from sum, int_102.Sub.transform_submodule_one] using key (mem_adjoin_iff_exists_preimage e)

variable {e}
theorem eq_sup_inf_cutoff (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) :
    S = (mem_adjoin_iff_exists_preimage e).sup fun m => S ⊓ local_sq_error_cutoff_estimate e m := by
  obtain ⟨π, -, prime_degree_bounds_map_cast_int_matrix, -, -, cover, the_104⟩ := bounded_lie_equations e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((the_104 S).1 hS m)
    (prime_degree_bounds_map_cast_int_matrix m S))) (Finset.sup_le fun m _ => inf_le_left)

section ParameterFamilyControl
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ local_sq_error_cutoff_estimate e m)
include hA
theorem sup_inf_cutoff (m : ℤ) : s.sup A ⊓ local_sq_error_cutoff_estimate e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, ske_100, -, -⟩ := bounded_lie_equations e
  refine le_antisymm ((sub m _).trans (transform_finset_sup_le _ s fun k hk => ?_)) ?_
  · by_cases global_bound_of_local_estimates_1 : k = m
    · subst global_bound_of_local_estimates_1; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (ske_100 m k _ (Ne.symm global_bound_of_local_estimates_1) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem filtration_compatible_piece (m : ℤ) : Mri_100.filtration_pair_compatible_1 e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, ske_100, -, the_104⟩ := bounded_lie_equations e
  refine (the_104 _).2 fun k => ?_
  by_cases global_bound_of_local_estimates_1 : k = m
  · exact global_bound_of_local_estimates_1 ▸ self k _ (hA k)
  · exact (ske_100 k m _ global_bound_of_local_estimates_1 (hA m)).trans bot_le

theorem filtration_compatible_finset_sup : Mri_100.filtration_pair_compatible_1 e.z e.z' (s.sup A) :=
  e.adj_100.filtration_pair_compatible_finset_sup s fun m _ => filtration_compatible_piece hA m

theorem val_finset_sup_eq_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using sup_inf_cutoff s hA a)
    have := Con_101.sym_101 (A a) (s.sup A)
    rw [meet, CompleteValuedLattice.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end ParameterFamilyControl

theorem core_sup_eq_top (e : weighted_atlas_transform.CoreHypotheses M) : (mem_adjoin_iff_exists_preimage e).sup (local_sq_error_cutoff_estimate e) = ⊤ := by
  simpa using (eq_sup_inf_cutoff e.adj_100.filtration_pair_compatible_top).symm

theorem cutoff_eq_bot_of_not_mem {m : ℤ} (hm : m ∉ mem_adjoin_iff_exists_preimage e) : local_sq_error_cutoff_estimate e m = ⊥ := by
  simpa [core_sup_eq_top, hm] using sup_inf_cutoff (mem_adjoin_iff_exists_preimage e) (fun k => le_refl (local_sq_error_cutoff_estimate e k)) m

theorem valuation_cutoff_decomposition (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) :
    val S = ∑ m ∈ mem_adjoin_iff_exists_preimage e, val (S ⊓ local_sq_error_cutoff_estimate e m) :=
  (congrArg val (eq_sup_inf_cutoff hS)).trans (val_finset_sup_eq_sum _ fun m => inf_le_right)

theorem eq_of_inf_cutoffs_eq (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) (hT : Mri_100.filtration_pair_compatible_1 e.z e.z' T)
    (h : ∀ m ∈ mem_adjoin_iff_exists_preimage e, S ⊓ local_sq_error_cutoff_estimate e m = T ⊓ local_sq_error_cutoff_estimate e m) : S = T :=
  (eq_sup_inf_cutoff hS).trans ((Finset.sup_congr rfl h).trans (eq_sup_inf_cutoff hT).symm)

def com_108 (e : weighted_atlas_transform.CoreHypotheses M) (m : ℤ) : M.Sub Unit := ((mem_adjoin_iff_exists_preimage e).erase m).sup (local_sq_error_cutoff_estimate e)

theorem cutoff_inf_comap_eq_bot (e : weighted_atlas_transform.CoreHypotheses M) (m : ℤ) : local_sq_error_cutoff_estimate e m ⊓ com_108 e m = ⊥ := by
  simpa [com_108, inf_comm] using sup_inf_cutoff ((mem_adjoin_iff_exists_preimage e).erase m) (fun k => le_refl (local_sq_error_cutoff_estimate e k)) m

theorem submodule_eq_sup_cutoff_parts (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) (m : ℤ) :
    S = (S ⊓ local_sq_error_cutoff_estimate e m) ⊔ (S ⊓ com_108 e m) := by
  refine le_antisymm ((eq_sup_inf_cutoff hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases global_bound_of_local_estimates_1 : k = m
  · exact global_bound_of_local_estimates_1 ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := local_sq_error_cutoff_estimate e) (Finset.mem_erase.2 ⟨global_bound_of_local_estimates_1, hk⟩))).trans
      le_sup_right

theorem cutoff_pair_compatible {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' e.z)
    (hz' : Mri_100.weighted_witt_matrix_condition n n' e.z') (m : ℤ) : Mri_100.filtration_pair_compatible_1 n n' (local_sq_error_cutoff_estimate e m) :=
  (h.filtration_compatible_sup_inf (hz _) (hz' _)).2

theorem filtration_pair_compatible_comap {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hz : Mri_100.weighted_witt_matrix_condition n n' e.z)
    (hz' : Mri_100.weighted_witt_matrix_condition n n' e.z') (m : ℤ) : Mri_100.filtration_pair_compatible_1 n n' (com_108 e m) :=
  h.filtration_pair_compatible_finset_sup _ fun k _ => cutoff_pair_compatible h hz hz' k

theorem residual_pairing_cutoff_estimate (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) {x : M.F} (hx : Mri_100.weighted_witt_matrix_condition e.z e.z' x) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x = ∑ m ∈ mem_adjoin_iff_exists_preimage e, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ local_sq_error_cutoff_estimate e m)) x := by
  simp only [Mri_100.step_pairing_eq_integral]
  rw [← integral_finsetSum _ fun m _ => Mri_100.integrable_meet_step_sub _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, valuation_cutoff_decomposition (e.adj_100.filtration_compatible_sup_inf hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [valuation_cutoff_decomposition hS, Finset.sum_const_zero.symm]

theorem residual_bilinear_form_identity {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) y := by
  simp only [Mri_100.step_pairing_eq_integral, inf_comm S, h]

end Ari_102.PrimeLocalAnalysis
