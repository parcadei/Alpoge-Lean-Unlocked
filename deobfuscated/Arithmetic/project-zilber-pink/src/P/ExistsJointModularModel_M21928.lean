module

public import P.TransferInvariantValuationPredicate_M24813
public import P.Core_M38654

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def tensor_identity (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def submodule_uncurry_order_iso : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_uncurry_iff {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ submodule_uncurry_order_iso A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem tensor_identity_action_eq (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => arithmeticAction_1 W (tensor_identity κ t) x (j, k)) = arithmeticAction_1 (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [binary_map_apply_eq_sum, tensor_identity, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem uncurry_comap_tensor_identity (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    submodule_uncurry_order_iso (B.comap (arithmeticAction_1 (κ → W) t)) = (submodule_uncurry_order_iso B).comap (arithmeticAction_1 W (tensor_identity κ t)) := by
  ext x
  simp only [mem_uncurry_iff, Submodule.mem_comap, tensor_identity_action_eq]

theorem uncurry_map_tensor_identity (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    submodule_uncurry_order_iso (A.map (arithmeticAction_1 (κ → W) t)) = (submodule_uncurry_order_iso A).map (arithmeticAction_1 W (tensor_identity κ t)) := by
  ext x
  simp only [mem_uncurry_iff, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((tensor_identity_action_eq t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (tensor_identity_action_eq t z).symm⟩
end Module

namespace int_102
variable (M : int_102.{u} R) (κ : Type) [Fintype κ]

theorem uncurry_submodule_family_axioms : SubmoduleFamilyAxioms R (κ → M.W) fun ι => {A | submodule_uncurry_order_iso A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [uncurry_map_tensor_identity] using M.map_mem _ hA
  mem_comap_of_mem_fixed t _ hB := by simpa [uncurry_comap_tensor_identity] using M.mem_comap_of_mem_fixed _ hB

def exists_joint_modular_model : int_102.{u} R := reindex_bounded_family (κ → M.W) (fun ι => {A | submodule_uncurry_order_iso A ∈ M.D (ι × κ)}) (uncurry_submodule_family_axioms M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.exists_joint_modular_model κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨submodule_uncurry_order_iso (W := M.W) A.1, A.2⟩
  invFun B := ⟨(submodule_uncurry_order_iso (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (submodule_uncurry_order_iso.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (submodule_uncurry_order_iso.symm_apply_apply A.1)
  right_inv B := Subtype.ext (submodule_uncurry_order_iso.apply_symm_apply B.1)
  map_rel_iff' := submodule_uncurry_order_iso.le_iff_le

theorem mem_right_pullback_iff {A : (M.exists_joint_modular_model κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem mem_flat_symm_iff {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.exists_joint_modular_model κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (mem_right_pullback_iff (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem derivation_compatibility_of_basis (t : Matrix ι' ι R) (A : (M.exists_joint_modular_model κ).Sub ι) :
    flat (A.map t) = (flat A).map (tensor_identity κ t) :=
  Subtype.ext (uncurry_map_tensor_identity t A.1)

theorem flat_map_tensor_identity (t : Matrix ι' ι R) (B : (M.exists_joint_modular_model κ).Sub ι') :
    flat (B.exi_108 t) = (flat B).exi_108 (tensor_identity κ t) :=
  Subtype.ext (uncurry_comap_tensor_identity t B.1)

def lift_subspace (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.exists_joint_modular_model κ).Sub ι :=
  flat.symm (Sub.wei_100 fun _ : κ => A)

theorem flat_lift_subspace_eq_product (A : M.Sub ι) : flat (lift_subspace κ A) = Sub.wei_100 fun _ : κ => A :=
  flat.apply_symm_apply _

theorem mem_lift_subspace_iff {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (lift_subspace κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [lift_subspace, mem_flat_symm_iff, Sub.mem_weighted_product_iff]

omit [Fintype κ] [Fintype ι'] in
theorem action_apply_coordinate (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => arithmeticAction_1 (κ → M.W) t x j k) = arithmeticAction_1 M.W t fun i => x i k := by
  funext j
  simp only [binary_map_apply_eq_sum, Finset.sum_apply, Pi.smul_apply]

theorem lift_subspace_step (t : Matrix ι' ι R) (B : M.Sub ι') :
    lift_subspace κ (B.exi_108 t) = (lift_subspace κ B).exi_108 t := by
  ext x
  exact mem_lift_subspace_iff.trans ((Sub.mem_matrix_preimage_iff.trans mem_lift_subspace_iff).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (action_apply_coordinate t x k)).to_iff.trans Sub.mem_matrix_preimage_iff.symm)).symm

theorem lift_subspace_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    lift_subspace κ (A.map t) = (lift_subspace κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.variable_pow_eq_sum_iff_map.mp (mem_lift_subspace_iff.mp h k)
    refine Sub.variable_pow_eq_sum_iff_map.mpr ⟨fun i k => y k i, mem_lift_subspace_iff.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (action_apply_coordinate t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.variable_pow_eq_sum_iff_map.mp h
    exact mem_lift_subspace_iff.mpr fun k =>
      Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, mem_lift_subspace_iff.mp hz k, (action_apply_coordinate t z k).symm⟩

def joint_model_hom (M : int_102.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.exists_joint_modular_model κ) where
  app _ _ :=
    { toFun := lift_subspace κ
      map_sup' A B := flat.injective <| by simp [flat_lift_subspace_eq_product, Sub.weighted_product_sup]
      map_inf' A B := flat.injective <| by simp [flat_lift_subspace_eq_product, Sub.weighted_product_inf]
      map_top' := flat.injective <| by simp [flat_lift_subspace_eq_product]
      map_bot' := flat.injective <| by simp [flat_lift_subspace_eq_product] }
  map_polynomial_action := lift_subspace_map
  matrix_identity_2 := lift_subspace_step
end int_102

namespace Fin_101
variable (M : Fin_101.{u} R) (κ : Type) [Fintype κ]
open int_102

theorem flat_rel_eq_zero_of_le : SubobjectDistanceAxioms (M.toint_102.exists_joint_modular_model κ) fun A B => M.rel (flat A) (flat B) where
  ree_100 h := M.ree_100 (flat.monotone h)
  rel_inf_right A B := by simpa using M.rel_inf_right (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [derivation_compatibility_of_basis, flat_map_tensor_identity] using M.rel_map (tensor_identity κ t) (flat A) (flat B)

theorem strict_complete_relative_measure_reindex :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (M.toint_102.exists_joint_modular_model κ) (fun A B => M.rel (flat A) (flat B))
      (flat_rel_eq_zero_of_le M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := Fin_101.rel_ne_top_of_generic_fiberwise _ _

def exists_joint_modular_model : Fin_101.{u} R :=
  Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (M.toint_102.exists_joint_modular_model κ) (fun A B => M.rel (flat A) (flat B)) (flat_rel_eq_zero_of_le M κ))
    (strict_complete_relative_measure_reindex M κ)

variable {M κ} [Fintype ι]

theorem multiplier_of_joint_subobject (A : (M.toint_102.exists_joint_modular_model κ).Sub ι) : eta_100 (M := M.exists_joint_modular_model κ) A = eta_100 (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end Fin_101
end Ari_102
