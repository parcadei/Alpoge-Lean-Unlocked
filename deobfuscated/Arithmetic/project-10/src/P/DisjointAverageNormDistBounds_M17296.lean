module

public import P.ExistsResidueSpecialization_M66984
public import P.ExistsAnalyticInverseAdd_M70407

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (O : M.Sub Unit)

def exists_multiple_of_eigenvalue_mem : M.W →ₗ[K] (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective_quotient_comp_left : Function.Surjective (exists_multiple_of_eigenvalue_mem O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem projection_eq_zero_iff_const_mem {w : M.W} : exists_multiple_of_eigenvalue_mem O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem preserves_zero_eigenspace {f : M.toint_102.admissible_endomorphisms} (hf : Stab f O) {w : M.W} (hw : exists_multiple_of_eigenvalue_mem O w = 0) : exists_multiple_of_eigenvalue_mem O (f.1 w) = 0 :=
  projection_eq_zero_iff_const_mem.2 (hf ⟨_, projection_eq_zero_iff_const_mem.1 hw, rfl⟩)

theorem mem_specialization_iff {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (exists_residue_specialization ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => exists_multiple_of_eigenvalue_mem O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => exists_multiple_of_eigenvalue_mem O (x i)) ∈ (exists_residue_specialization ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ deriv_eq_sum_of_weighted_sum fun _ => O).1 := by
    have h := (exists_subquotient_order_hom ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [product_top_eq_top, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => surjective_quotient_comp_left O (y i)
    obtain rfl : (fun i => exists_multiple_of_eigenvalue_mem O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_adjoin_inv_iff_mul_pow_mem.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, projection_eq_zero_iff_const_mem.2 ((mem_coordinate_product_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem residue_specialization_top : exists_residue_specialization ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := surjective_quotient_comp_left O (y ())
  exact mem_specialization_iff.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem quotient_le_iff_le_sup {S T : M.Sub Unit} : exists_residue_specialization ⊤ O le_top Unit S ≤ exists_residue_specialization ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := mem_specialization_iff.1 (h (mem_specialization_iff.2 ⟨x, hx, rfl⟩))
    refine Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨a, ha, x - a, (projection_eq_zero_iff_const_mem (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_specialization_iff.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_adjoin_inv_iff_mul_pow_mem.1 (h hx)
    refine mem_specialization_iff.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (projection_eq_zero_iff_const_mem (w := b i)).2 hb, add_zero]

theorem residue_specialization_isup {J : Sort*} (A : J → M.Sub Unit) :
    exists_residue_specialization ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, exists_residue_specialization ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (exists_residue_specialization ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := residue_specialization_surjective_1 ⊤ O le_top Unit (⨆ j, exists_residue_specialization ⊤ O le_top Unit (A j))
  rw [← hT, quotient_le_iff_le_sup]
  exact iSup_le fun j => quotient_le_iff_le_sup.1 (hT ▸ le_iSup (fun j => exists_residue_specialization ⊤ O le_top Unit (A j)) j)

theorem specialization_measure_le (S : M.Sub Unit) : Fin_101.eta_100 (exists_residue_specialization ⊤ O le_top Unit S) ≤ Fin_101.eta_100 S := by
  rw [exists_restricted_matrix_bounds, product_top_eq_top, inf_top_eq]
  exact sub_le_self _ (Fin_101.subspace_measure_nonneg_1 _)

theorem generation_of_principal_parts {f : M.toint_102.admissible_endomorphisms} (hf : Stab f O) :
    ∃ g : (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms, ∀ w, g.1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1 w) := by
  obtain ⟨s, hs⟩ := (exists_multiple_of_eigenvalue_mem O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surjective_quotient_comp_left O))
  have key : ∀ w, (exists_multiple_of_eigenvalue_mem O ∘ₗ f.1 ∘ₗ s) (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1 w) := fun w => by
    have h : exists_multiple_of_eigenvalue_mem O (s (exists_multiple_of_eigenvalue_mem O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using preserves_zero_eigenspace hf h
  refine ⟨⟨exists_multiple_of_eigenvalue_mem O ∘ₗ f.1 ∘ₗ s, (exists_residue_specialization ⊤ O le_top _ (lattice_product_comparison f)).1, (exists_residue_specialization ⊤ O le_top _ (lattice_product_comparison f)).2, fun y => ?_⟩, key⟩
  rw [mem_specialization_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← mem_block_constraint_iff.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := surjective_quotient_comp_left O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, mem_block_constraint_iff.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem admissible_endomorphism_ext {g g' : (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms} (h : ∀ w, g.1 (exists_multiple_of_eigenvalue_mem O w) = g'.1 (exists_multiple_of_eigenvalue_mem O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((surjective_quotient_comp_left O).forall.2 h))

variable (O) in
theorem exists_algebra_hom_on_weights : ∃ Φ : stabilizer_subalgebra O →ₐ[K] (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms,
    ∀ f w, (Φ f).1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1.1 w) := by
  choose φ h using fun f : stabilizer_subalgebra O => generation_of_principal_parts f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, admissible_endomorphism_ext fun w => h 1 w⟩, fun f g => admissible_endomorphism_ext fun w => ?_⟩, admissible_endomorphism_ext fun w => ?_,
    fun f g => admissible_endomorphism_ext fun w => ?_⟩ fun c f => admissible_endomorphism_ext fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def to_admissible_endomorphisms : stabilizer_subalgebra O →ₐ[K] (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms := (exists_algebra_hom_on_weights O).choose

theorem eigenvalue_multiple_map (f : stabilizer_subalgebra O) (w : M.W) : (to_admissible_endomorphisms O f).1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1.1 w) :=
  (exists_algebra_hom_on_weights O).choose_spec f w

theorem specialization_endomorphism_eq (f : stabilizer_subalgebra O) (S : M.Sub Unit) :
    (exists_residue_specialization ⊤ O le_top Unit S).transform_submodule (to_admissible_endomorphisms O f) = exists_residue_specialization ⊤ O le_top Unit (S.transform_submodule f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_specialization_iff.1 hz
    exact mem_specialization_iff.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (eigenvalue_multiple_map f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem_specialization_iff.1 hy
    exact ⟨_, mem_specialization_iff.2 ⟨x, hx, rfl⟩, funext fun i => eigenvalue_multiple_map f _⟩

theorem residue_specialization_restrict (f : stabilizer_subalgebra O) : res_100 (to_admissible_endomorphisms O f) = exists_residue_specialization ⊤ O le_top Unit (res_100 f.1) := by
  rw [res_100, ← residue_specialization_top, specialization_endomorphism_eq, res_100]

theorem admissible_endomorphism_eq_zero_of_le {f : stabilizer_subalgebra O} (h : res_100 f.1 ≤ O) : to_admissible_endomorphisms O f = 0 :=
  admissible_endomorphism_ext fun w => (eigenvalue_multiple_map f w).trans (projection_eq_zero_iff_const_mem.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.disjoint_average_norm_dist_bounds {f : stabilizer_subalgebra O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (to_admissible_endomorphisms O f) (exists_residue_specialization ⊤ O le_top Unit T) :=
  (specialization_endomorphism_eq f T).trans_le ((exists_residue_specialization ⊤ O le_top Unit).mono h)
end Ari_102.PrimeLocalAnalysis
