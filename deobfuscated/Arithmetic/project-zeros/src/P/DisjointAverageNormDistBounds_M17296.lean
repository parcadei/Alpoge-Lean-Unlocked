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

theorem surjective_quotient_comp_left : Function.Surjective (exists_multiple_of_eigenvalue_mem O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem projection_eq_zero_iff_const_mem {w : M.W} : exists_multiple_of_eigenvalue_mem O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem preserves_zero_eigenspace {f : M.toint_102.admissible_endomorphisms} (hf : Stab f O) {w : M.W} (hw : exists_multiple_of_eigenvalue_mem O w = 0) : exists_multiple_of_eigenvalue_mem O (f.1 w) = 0 :=
  projection_eq_zero_iff_const_mem.2 (int_102.Sub.le_iff_pointwise.1 hf (int_102.Sub.mem_transform_submodule_iff.2 ⟨_, projection_eq_zero_iff_const_mem.1 hw, rfl⟩))

theorem mem_specialization_iff {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (exists_residue_specialization ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => exists_multiple_of_eigenvalue_mem O (x i)) = y := by
  have spec := (exists_subquotient_order_hom ⊤ O le_top).choose_spec ι S
  simp only [product_top_eq_top, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => surjective_quotient_comp_left O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => exists_multiple_of_eigenvalue_mem O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      projection_eq_zero_iff_const_mem.2 ((mem_coordinate_product_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem residue_specialization_top : exists_residue_specialization ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := residue_specialization_surjective_1 ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((exists_residue_specialization ⊤ O le_top Unit).monotone le_top))

theorem quotient_le_iff_le_sup {S T : M.Sub Unit} : exists_residue_specialization ⊤ O le_top Unit S ≤ exists_residue_specialization ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => int_102.Sub.le_iff_pointwise.2 fun x hx => ?_, fun h => int_102.Sub.le_iff_pointwise.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := mem_specialization_iff.1 (int_102.Sub.le_iff_pointwise.1 h (mem_specialization_iff.2 ⟨x, hx, rfl⟩))
    have hxt : exists_multiple_of_eigenvalue_mem O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, projection_eq_zero_iff_const_mem.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := mem_specialization_iff.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (int_102.Sub.le_iff_pointwise.1 h hx)
    refine mem_specialization_iff.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (projection_eq_zero_iff_const_mem (w := o i)).2 ho, add_zero]

theorem residue_specialization_isup {J : Sort*} (A : J → M.Sub Unit) :
    exists_residue_specialization ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, exists_residue_specialization ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (exists_residue_specialization ⊤ O le_top Unit)
      (fun X => (residue_specialization_surjective_1 ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := quotient_le_iff_le_sup (O := O) (S := S) (T := (residue_specialization_surjective_1 ⊤ O le_top Unit X).choose)
    rwa [(residue_specialization_surjective_1 ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem specialization_measure_le (S : M.Sub Unit) : Fin_101.eta_100 (exists_residue_specialization ⊤ O le_top Unit S) ≤ Fin_101.eta_100 S := by
  have h₁ := Fin_101.subspace_measure_nonneg_1 (S ⊓ deriv_eq_sum_of_weighted_sum fun _ : Unit => O)
  have h₂ := Fin_101.subspace_measure_strict_mono.monotone (inf_le_left : (S ⊓ deriv_eq_sum_of_weighted_sum fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [exists_restricted_matrix_bounds]
  linarith

theorem generation_of_principal_parts {f : M.toint_102.admissible_endomorphisms} (hf : Stab f O) :
    ∃ g : (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms, ∀ w, g.1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => int_102.Sub.le_iff_pointwise.1 hf (int_102.Sub.mem_transform_submodule_iff.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (exists_residue_specialization ⊤ O le_top (Unit ⊕ Unit) (int_102.lattice_product_comparison f)).1, (exists_residue_specialization ⊤ O le_top (Unit ⊕ Unit) (int_102.lattice_product_comparison f)).2,
    fun y => mem_specialization_iff.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show exists_multiple_of_eigenvalue_mem O (x (.inr ())) = φ (exists_multiple_of_eigenvalue_mem O (x (.inl ())))
    rw [hφ, int_102.mem_block_constraint_iff.1 hx]
  · obtain ⟨a, ha⟩ := surjective_quotient_comp_left O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), int_102.mem_block_constraint_iff.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem admissible_endomorphism_ext {g g' : (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms} (h : ∀ w, g.1 (exists_multiple_of_eigenvalue_mem O w) = g'.1 (exists_multiple_of_eigenvalue_mem O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := surjective_quotient_comp_left O q; exact h w)

variable (O) in
theorem exists_algebra_hom_on_weights : ∃ Φ : stabilizer_subalgebra O →ₐ[K] (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms,
    ∀ f w, (Φ f).1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1.1 w) := by
  choose g hg using fun f : stabilizer_subalgebra O => generation_of_principal_parts (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := admissible_endomorphism_ext fun w => by rw [hg]; rfl
            map_mul' := fun a b => admissible_endomorphism_ext fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (exists_multiple_of_eigenvalue_mem O w))
              rw [hg, hg]
              rfl
            map_zero' := admissible_endomorphism_ext fun w => by rw [hg]; exact map_zero (exists_multiple_of_eigenvalue_mem O)
            map_add' := fun a b => admissible_endomorphism_ext fun w => by
              rw [hg]
              show exists_multiple_of_eigenvalue_mem O (a.1.1 w + b.1.1 w) = (g a).1 (exists_multiple_of_eigenvalue_mem O w) + (g b).1 (exists_multiple_of_eigenvalue_mem O w)
              rw [map_add, hg, hg]
            commutes' := fun c => admissible_endomorphism_ext fun w => by
              rw [hg]; exact map_smul (exists_multiple_of_eigenvalue_mem O) c w }, hg⟩

variable (O) in
def to_admissible_endomorphisms : stabilizer_subalgebra O →ₐ[K] (weighted_atlas_transform.sq_le_sum_norm_pow_sq ⊤ O le_top).toint_102.admissible_endomorphisms := (exists_algebra_hom_on_weights O).choose

theorem eigenvalue_multiple_map (f : stabilizer_subalgebra O) (w : M.W) : (to_admissible_endomorphisms O f).1 (exists_multiple_of_eigenvalue_mem O w) = exists_multiple_of_eigenvalue_mem O (f.1.1 w) :=
  (exists_algebra_hom_on_weights O).choose_spec f w

theorem specialization_endomorphism_eq (f : stabilizer_subalgebra O) (S : M.Sub Unit) :
    (exists_residue_specialization ⊤ O le_top Unit S).transform_submodule (to_admissible_endomorphisms O f) = exists_residue_specialization ⊤ O le_top Unit (S.transform_submodule f.1) := by
  refine int_102.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_specialization_iff.1 hz
    exact mem_specialization_iff.2 ⟨_, int_102.Sub.mem_transform_submodule_iff.2 ⟨x, hx, rfl⟩, funext fun i => (eigenvalue_multiple_map f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := mem_specialization_iff.1 hy
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hx'
    exact int_102.Sub.mem_transform_submodule_iff.2 ⟨_, mem_specialization_iff.2 ⟨x, hx, rfl⟩, funext fun i => eigenvalue_multiple_map f (x i)⟩

theorem residue_specialization_restrict (f : stabilizer_subalgebra O) : res_100 (to_admissible_endomorphisms O f) = exists_residue_specialization ⊤ O le_top Unit (res_100 f.1) := by
  unfold res_100
  rw [← specialization_endomorphism_eq, residue_specialization_top]

theorem admissible_endomorphism_eq_zero_of_le {f : stabilizer_subalgebra O} (h : res_100 f.1 ≤ O) : to_admissible_endomorphisms O f = 0 := admissible_endomorphism_ext fun w => by
  rw [eigenvalue_multiple_map]
  exact projection_eq_zero_iff_const_mem.2 (int_102.Sub.le_iff_pointwise.1 h (int_102.Sub.mem_transform_submodule_iff.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.disjoint_average_norm_dist_bounds {f : stabilizer_subalgebra O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (to_admissible_endomorphisms O f) (exists_residue_specialization ⊤ O le_top Unit T) := by
  show (exists_residue_specialization ⊤ O le_top Unit T).transform_submodule (to_admissible_endomorphisms O f) ≤ _
  rw [specialization_endomorphism_eq]
  exact (exists_residue_specialization ⊤ O le_top Unit).monotone h
end Ari_102.PrimeLocalAnalysis
