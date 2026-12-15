import P.ResidueFieldSpecialization_M48605
import P.GaloisFamilyEstimate_M09177
import P.BasePreservingActionOnLattice_M88240
import P.RelNeTopOfGenericFiberwise_M49735

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem arithmetic_action_map_1 [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arithmeticAction_1 W (t.map (algebraMap K K')) x = arithmeticAction_1 W t x := by
  funext k
  simp only [binary_map_apply_eq_sum, Matrix.map_apply, algebraMap_smul]

theorem restrict_scalars_map_action [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arithmeticAction_1 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arithmeticAction_1 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmetic_action_map_1]

theorem restrict_scalars_comap_action [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arithmeticAction_1 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arithmeticAction_1 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmetic_action_map_1]

theorem restrict_scalars_comap_precomposition (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem map_cast_int_matrix_algebra_map {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (cast_int_matrix K t).map (algebraMap K K') = cast_int_matrix K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : Fin_101.{0} K')

@[reducible] def restricted_scalar_module : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] restricted_scalar_module

theorem restricted_scalar_tower : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] restricted_scalar_tower

def restricted_subspaces (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem restricted_submodule_family_axioms_1 : SubmoduleFamilyAxioms K M.W (restricted_subspaces K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, restrict_scalars_map_action t B⟩
  mem_comap_of_mem_fixed t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.mem_comap_of_mem_fixed (t.map (algebraMap K K')) hC, restrict_scalars_comap_action t C⟩

def field_intertwining_data : int_102.{0} K := int_102.reindex_bounded_family M.W (restricted_subspaces K M) (restricted_submodule_family_axioms_1 K M)

theorem exists_restrict_scalars_eq {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (field_intertwining_data K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def subspace_order_iso (ι : Type) [Fintype ι] : M.Sub ι ≃o (field_intertwining_data K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(exists_restrict_scalars_eq K M A.2).choose, (exists_restrict_scalars_eq K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (exists_restrict_scalars_eq K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_order_iso_map (t : Matrix κ ι K) (B : M.Sub ι) :
    subspace_order_iso K M κ (B.map (t.map (algebraMap K K'))) = (subspace_order_iso K M ι B).map t :=
  Subtype.ext (restrict_scalars_map_action t B.1)

theorem subspace_order_iso_matrix_bound (t : Matrix κ ι K) (B : M.Sub κ) :
    subspace_order_iso K M ι (B.exi_108 (t.map (algebraMap K K'))) = (subspace_order_iso K M κ B).exi_108 t :=
  Subtype.ext (restrict_scalars_comap_action t B.1)

theorem subspace_order_iso_symm_map (t : Matrix κ ι K) (A : (field_intertwining_data K M).Sub ι) :
    (subspace_order_iso K M κ).symm (A.map t) =
        ((subspace_order_iso K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, subspace_order_iso_map, OrderIso.apply_symm_apply]

theorem subspace_order_iso_symm_matrix_bound (t : Matrix κ ι K) (A : (field_intertwining_data K M).Sub κ) :
    (subspace_order_iso K M ι).symm (A.exi_108 t) =
        ((subspace_order_iso K M κ).symm A).exi_108 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, subspace_order_iso_matrix_bound, OrderIso.apply_symm_apply]

theorem subspace_iso_sum_index (B : M.Sub ι) (C : M.Sub κ) :
    subspace_order_iso K M (ι ⊕ κ) (B.sum_index_submodule C) = (subspace_order_iso K M ι B).sum_index_submodule (subspace_order_iso K M κ C) :=
  Subtype.ext <| by
    show (Ari_102.sum_index_submodule B.1 C.1).restrictScalars K =
        Ari_102.sum_index_submodule (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [Ari_102.sum_index_submodule, Submodule.restrictScalars_inf, restrict_scalars_comap_precomposition]

theorem subspace_order_iso_weighted_product {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subspace_order_iso K M (ι × J) (int_102.Sub.wei_100 B) = int_102.Sub.wei_100 fun j => subspace_order_iso K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, restrict_scalars_comap_precomposition]

variable (K M) in
abbrev local_subspace_distance {ι : Type} [Fintype ι] (A B : (field_intertwining_data K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subspace_order_iso K M ι).symm A) ((subspace_order_iso K M ι).symm B)

variable (K M) in
theorem restricted_subobject_distance_axioms : SubobjectDistanceAxioms (field_intertwining_data K M) (local_subspace_distance K M) where
  ree_100 h := M.ree_100 ((subspace_order_iso K M _).symm.monotone h)
  rel_inf_right A B := by simp only [local_subspace_distance, map_inf, M.rel_inf_right]
  rel_add h h' := M.rel_add ((subspace_order_iso K M _).symm.monotone h)
      ((subspace_order_iso K M _).symm.monotone h')
  rel_map t A B := by
    simp only [local_subspace_distance, map_sup, subspace_order_iso_symm_map, subspace_order_iso_symm_matrix_bound]
    exact M.rel_map _ _ _

variable (K M) in
theorem strict_complete_reindex : StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (field_intertwining_data K M) (local_subspace_distance K M)
    (restricted_subobject_distance_axioms K M)) where
  strict h := (subspace_order_iso K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subspace_order_iso K M _).symm (A n))
        ((subspace_order_iso K M _).symm.monotone.comp hA) h
      exact ⟨subspace_order_iso K M _ B, fun n => by simpa [local_subspace_distance] using le n, by
          simpa [local_subspace_distance] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subspace_order_iso K M _).symm (A n))
        ((subspace_order_iso K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subspace_order_iso K M _ B, fun n => by simpa [local_subspace_distance] using le n, by
          simpa [local_subspace_distance] using lim⟩⟩
  fin := by simpa [local_subspace_distance] using M.fin

variable (K M) in
def field_rank_measure : Fin_101.{0} K :=
  Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (field_intertwining_data K M) (local_subspace_distance K M) (restricted_subobject_distance_axioms K M))
      (strict_complete_reindex K M)

variable (K M) in
def subspace_order_equiv (ι : Type) [Fintype ι] : M.Sub ι ≃o (field_rank_measure K M).Sub ι := subspace_order_iso K M ι

theorem subspace_equiv_map (t : Matrix κ ι K) (B : M.Sub ι) :
    subspace_order_equiv K M κ (B.map (t.map (algebraMap K K'))) = (subspace_order_equiv K M ι B).map t :=
  subspace_order_iso_map t B

theorem subspace_order_equiv_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    subspace_order_equiv K M ι (B.exi_108 (t.map (algebraMap K K'))) = (subspace_order_equiv K M κ B).exi_108 t :=
  subspace_order_iso_matrix_bound t B

theorem subspace_order_equiv_symm_map (t : Matrix κ ι K) (A : (field_rank_measure K M).Sub ι) :
    (subspace_order_equiv K M κ).symm (A.map t) =
        ((subspace_order_equiv K M ι).symm A).map (t.map (algebraMap K K')) :=
  subspace_order_iso_symm_map t A

theorem subspace_order_equiv_symm_comap (t : Matrix κ ι K) (A : (field_rank_measure K M).Sub κ) :
    (subspace_order_equiv K M ι).symm (A.exi_108 t) =
        ((subspace_order_equiv K M κ).symm A).exi_108 (t.map (algebraMap K K')) :=
  subspace_order_iso_symm_matrix_bound t A

theorem subspace_order_equiv_sum (B : M.Sub ι) (C : M.Sub κ) :
    subspace_order_equiv K M (ι ⊕ κ) (B.sum_index_submodule C) = (subspace_order_equiv K M ι B).sum_index_submodule (subspace_order_equiv K M κ C) :=
  subspace_iso_sum_index B C

theorem subspace_order_equiv_weighted_product {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subspace_order_equiv K M (ι × J) (int_102.Sub.wei_100 B) = int_102.Sub.wei_100 fun j => subspace_order_equiv K M ι (B j) :=
  subspace_order_iso_weighted_product B

theorem restricted_subspace_rank (A : (field_rank_measure K M).Sub ι) :
    Fin_101.eta_100 (M := field_rank_measure K M) A = Fin_101.eta_100 ((subspace_order_equiv K M ι).symm A) := by
  show (M.rel ((subspace_order_iso K M ι).symm A) ((subspace_order_iso K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem subspace_multiplier_bound_1 (B : M.Sub ι) : Fin_101.eta_100 (M := field_rank_measure K M) (subspace_order_equiv K M ι B) =
    Fin_101.eta_100 B := by
  rw [restricted_subspace_rank, OrderIso.symm_apply_apply]

theorem subspace_equiv_sup_gradient {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) (subspace_order_equiv K M Unit (U i)) : (field_rank_measure K M).Sub ρ) =
      subspace_order_equiv K M ρ (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [Fin_101.isup_column_images_eq_product_map (M := field_rank_measure K M) v fun i => subspace_order_equiv K M Unit (U i),
    Fin_101.isup_column_images_eq_product_map (M := M) (v.map (algebraMap K K')) U, ← subspace_order_equiv_weighted_product, ← subspace_equiv_map]
  rfl

def field_rank_action {G : Type} [Group G] (a : Fin_101.AdmissibleSubobjectAction G M) : Fin_101.AdmissibleSubobjectAction G (field_rank_measure K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subspace_order_equiv K M ι ((a.hom g).app ι ((subspace_order_equiv K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      map_polynomial_action t A := by
        show subspace_order_equiv K M _ ((a.hom g).app _ ((subspace_order_equiv K M _).symm (A.map t))) =
          (subspace_order_equiv K M _ ((a.hom g).app _ ((subspace_order_equiv K M _).symm A))).map t
        rw [subspace_order_equiv_symm_map, (a.hom g).map_polynomial_action, subspace_equiv_map]
      matrix_identity_2 t A := by
        show subspace_order_equiv K M _ ((a.hom g).app _ ((subspace_order_equiv K M _).symm (A.exi_108 t))) =
          (subspace_order_equiv K M _ ((a.hom g).app _ ((subspace_order_equiv K M _).symm A))).exi_108 t
        rw [subspace_order_equiv_symm_comap, (a.hom g).matrix_identity_2, subspace_order_equiv_comap] }
  one ι _ A := by
    show subspace_order_equiv K M ι ((a.hom 1).app ι ((subspace_order_equiv K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subspace_order_equiv K M ι ((a.hom (g * h)).app ι ((subspace_order_equiv K M ι).symm A)) =
      subspace_order_equiv K M ι ((a.hom g).app ι ((subspace_order_equiv K M ι).symm
        (subspace_order_equiv K M ι ((a.hom h).app ι ((subspace_order_equiv K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  eta_100 g ι _ A := by
    show Fin_101.eta_100 (M := field_rank_measure K M)
        (subspace_order_equiv K M ι ((a.hom g).app ι ((subspace_order_equiv K M ι).symm A))) = _
    rw [subspace_multiplier_bound_1, a.eta_100, restricted_subspace_rank]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : NormalizedMeasureAction ℚ} {T : Closed_1}
  {b : PureSubobjectMap A.M T}

theorem equivariant_rank_preserving_restriction (r : ResidueFieldSpecialization A b K') :
    r.res.EquivariantRankPreservingMap (field_rank_measure K r.res.M)
        ⟨subspace_order_equiv K r.res.M Unit, (subspace_order_equiv K r.res.M Unit).monotone⟩
      (field_rank_action (⟨r.res.act, r.res.ratio_multiplier_eq⟩ : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) r.res.M)) where
  eta_100 := subspace_multiplier_bound_1
  top := (subspace_order_equiv K r.res.M Unit).map_top
  act g S := by
    show subspace_order_equiv K _ Unit ((r.res.act.hom g).app Unit
        ((subspace_order_equiv K _ Unit).symm (subspace_order_equiv K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show Fin_101.eta_100 (subspace_order_equiv K _ Unit _ ⊓ subspace_order_equiv K _ Unit _) = Fin_101.eta_100 _
    rw [← map_inf, subspace_multiplier_bound_1]
  power c _ _ _ _ v x a hx := by
    show Fin_101.eta_100 (M := field_rank_measure K r.res.M)
        (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => v k i) (subspace_order_equiv K _ Unit _)) =
      Fin_101.eta_100 (M := field_rank_measure K r.res.M)
          (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => v k i) (subspace_order_equiv K _ Unit _))
    rw [subspace_equiv_sup_gradient, subspace_equiv_sup_gradient, subspace_multiplier_bound_1, subspace_multiplier_bound_1]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def restrict_specialization (r : ResidueFieldSpecialization A b K') : ResidueFieldSpecialization A b K where
  res := (equivariant_rank_preserving_restriction K r).lifted_constraint_subspace
  red {ι} _ := ⟨fun S => subspace_order_equiv K r.res.M ι (r.red S), fun _ _ h =>
      (subspace_order_equiv K r.res.M ι).monotone (r.red.monotone h)⟩
  eventually_exists_bounded_ratio_multiplier_1 S := (subspace_multiplier_bound_1 _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
  residue_mem_adjoin x a hx := congrArg (subspace_order_equiv K r.res.M Unit) (r.residue_mem_adjoin x a hx)
  specialize_action g ι _ S := by
    show subspace_order_equiv K _ ι (r.red _) = subspace_order_equiv K _ ι ((r.res.act.hom g).app ι
      ((subspace_order_equiv K _ ι).symm (subspace_order_equiv K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.specialize_action]
  scalar_extension_subspace_comparison S S' := by
    show subspace_order_equiv K _ _ (r.red (S.sum_index_submodule S')) =
        (subspace_order_equiv K _ _ (r.red S)).sum_index_submodule (subspace_order_equiv K _ _ (r.red S'))
    rw [r.scalar_extension_subspace_comparison, subspace_order_equiv_sum]
  relation_bound_map_int_matrix t S := by
    obtain ⟨le, rel⟩ := r.relation_bound_map_int_matrix t S
    have e : (subspace_order_equiv K r.res.M _ (r.red S)).map (cast_int_matrix K t) =
        subspace_order_equiv K r.res.M _ ((r.red S).map (cast_int_matrix K' t)) := by
      rw [← subspace_equiv_map, map_cast_int_matrix_algebra_map]
    refine ⟨?_, ?_⟩
    · show (subspace_order_equiv K r.res.M _ (r.red S)).map (cast_int_matrix K t) ≤
          subspace_order_equiv K r.res.M _ (r.red _)
      rw [e]
      exact (subspace_order_equiv K r.res.M _).monotone le
    · show (field_rank_measure K r.res.M).rel (subspace_order_equiv K r.res.M _ (r.red _))
        ((subspace_order_equiv K r.res.M _ (r.red S)).map (cast_int_matrix K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subspace_order_equiv K r.res.M _).symm (subspace_order_equiv K r.res.M _ _))
        ((subspace_order_equiv K r.res.M _).symm (subspace_order_equiv K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def prime_specialization (A : DenseRationalPlaceSystem) (P : Nat.Primes) : ResidueFieldSpecialization A.toNormalizedMeasureAction (A.prime_measure_data_1 P) (prime_field_alg_closure P) where
  res := A.res P
  red := A.red P
  eventually_exists_bounded_ratio_multiplier_1 := A.eventually_exists_bounded_ratio_multiplier_1 P
  residue_mem_adjoin := A.residue_mem_adjoin P
  specialize_action := A.specialize_action P
  scalar_extension_subspace_comparison := A.scalar_extension_subspace_comparison P
  relation_bound_map_int_matrix := A.relation_bound_map_int_matrix P

end w_arith.AllDegreesForm_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102

theorem left_mul_matrix_map_equiv {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def base_change_order_hom {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem relation_preserved_by_equivalence {M : Fin_101.{0} K} {N : Fin_101.{0} K'} (B : Fin_101.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [Fin_101.rel_eq_of_real, Con_101.rel, Fin_101.val_eq_ratio_multiplier, ← InfHomClass.map_inf, B.app_preserves_bound]

variable [Algebra.IsAlgebraic K K']

theorem equivariant_rank_of_action (A : NormalizedMeasureAction K) {N : Fin_101.{0} K'} (B : Fin_101.BaseChange A.M N)
    {b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.EquivariantRankPreservingMap N (base_change_order_hom B Unit) b where
  eta_100 := B.app_preserves_bound Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.app_preserves_bound Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem matrix_image_rank_comparison [Fintype K] {M : Fin_101.{0} K} {N : Fin_101.{0} K'}
    (B : Fin_101.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    Fin_101.eta_100 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        Fin_101.eta_100 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ProjectiveMatrix.exists_common_field_of_definition t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (ProjectiveMatrix.basis_card_pos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_map_equiv]

theorem uniform_matrix_image_rank_bound [Fintype K] {A : NormalizedMeasureAction ℚ} {T : Closed_1} {b : PureSubobjectMap A.M T}
    (r : ResidueFieldSpecialization A b K) :
    ∃ r' : ResidueFieldSpecialization A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        Fin_101.eta_100 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_finite_rank_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.base_preserving_action_on_lattice ⟨r.res.act, r.res.ratio_multiplier_eq⟩
  refine ⟨{ res := (equivariant_rank_of_action r.res B fun g => ha g Unit).lifted_constraint_subspace
            red := (base_change_order_hom B _).comp r.red
            eventually_exists_bounded_ratio_multiplier_1 := fun S => (B.app_preserves_bound _ _).trans (r.eventually_exists_bounded_ratio_multiplier_1 S)
            residue_mem_adjoin := fun x c hx => congrArg (B.app Unit) (r.residue_mem_adjoin x c hx)
            specialize_action := fun g ι _ S => (congrArg (B.app ι) (r.specialize_action g ι S)).trans (ha g ι _).symm
            scalar_extension_subspace_comparison := fun S S' => (congrArg (B.app _) (r.scalar_extension_subspace_comparison S S')).trans (B.map_sum_index_submodule _ _)
            relation_bound_map_int_matrix := fun t S => ?_ }, fun t S => matrix_image_rank_comparison B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.relation_bound_map_int_matrix t S
  have e := B.map_polynomial_action (cast_int_matrix K t) (r.red S)
  rw [map_cast_int_matrix_algebra_map] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relation_preserved_by_equivalence B _ _).trans_le rel)⟩

end w_arith.AllDegreesForm_1

end

end
