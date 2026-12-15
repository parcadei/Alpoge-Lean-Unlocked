module
public import P.SubspaceOfVanishingRelError_M08446

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

attribute [local instance 2000] Pi.Function.module int_102.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed_1)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def automorphy_submodule_family (κ : Type) : Set (Submodule O (κ → WeightedAutomorphyFactor ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ weighted_submodule_family ω T κ}

theorem tensor_coordinate_equiv_mem {S : Submodule O (κ → WeightedAutomorphyFactor ω T.W)} :
    S ∈ automorphy_submodule_family ω T κ ↔
      (S.restrictScalars ℤ).map (tensor_coordinate_equiv ω T.W κ : (κ → WeightedAutomorphyFactor ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem weighted_submodule_family_axioms_1 : SubmoduleFamilyAxioms O (WeightedAutomorphyFactor ω T.W) (automorphy_submodule_family ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → WeightedAutomorphyFactor ω T.W)).restrictScalars ℤ ∈ weighted_submodule_family ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (weighted_submodule_family_axioms ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ weighted_submodule_family ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (weighted_submodule_family_axioms ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ weighted_submodule_family ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (weighted_submodule_family_axioms ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [tensor_coordinate_equiv_mem, tensor_coordinates_map_eq]
    exact T.map_mem _ ((tensor_coordinate_equiv_mem ω T).mp hS)
  mem_comap_of_mem_fixed t S hS := by
    rw [tensor_coordinate_equiv_mem, tensor_coordinates_comap_eq]
    exact T.mem_comap_of_mem_fixed _ ((tensor_coordinate_equiv_mem ω T).mp hS)

def standard_matrix_model : int_102 O := int_102.reindex_bounded_family (WeightedAutomorphyFactor ω T.W) (automorphy_submodule_family ω T) (weighted_submodule_family_axioms_1 ω T)

def underlying_automorphy_submodule (A : (integer_intertwining_data ω T).Sub κ) : Submodule O (κ → WeightedAutomorphyFactor ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (integer_intertwining_data ω T).W)) : Set (κ → (integer_intertwining_data ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def subspace_order_iso_1 (κ : Type) [Fintype κ] : (standard_matrix_model ω T).Sub κ ≃o (integer_intertwining_data ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨underlying_automorphy_submodule ω T A, by
    change (underlying_automorphy_submodule ω T A).restrictScalars ℤ ∈ weighted_submodule_family ω T κ
    have e : (underlying_automorphy_submodule ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def submodule_pair_measure (f : ℕ) {κ : Type} [Fintype κ] (A B : (standard_matrix_model ω T).Sub κ) : ℝ≥0∞ :=
  subspace_distance_2 ω T f (subspace_order_iso_1 ω T κ A) (subspace_order_iso_1 ω T κ B)

theorem block_image_expand (t : Matrix κ' κ O) (A : (standard_matrix_model ω T).Sub κ) :
    expand_submodule ω T κ' (subspace_order_iso_1 ω T κ' (A.map t)) = block_matrix_image T ω t (expand_submodule ω T κ (subspace_order_iso_1 ω T κ A)) :=
  Subtype.ext (tensor_coordinates_map_eq ω T.W t A.1)

theorem block_matrix_expand (t : Matrix κ' κ O) (B : (standard_matrix_model ω T).Sub κ') :
    expand_submodule ω T κ (subspace_order_iso_1 ω T κ (B.exi_108 t)) = subspace_pullback T ω t (expand_submodule ω T κ' (subspace_order_iso_1 ω T κ' B)) :=
  Subtype.ext (tensor_coordinates_comap_eq ω T.W t B.1)

theorem weighted_subobject_distance_axioms (f : ℕ) : SubobjectDistanceAxioms (standard_matrix_model ω T) (submodule_pair_measure ω T f) where
  ree_100 h := (matrix_distance_axioms ω T f).ree_100 ((subspace_order_iso_1 ω T _).monotone h)
  rel_inf_right A B := by
    rw [submodule_pair_measure, submodule_pair_measure, map_inf]
    exact (matrix_distance_axioms ω T f).rel_inf_right _ _
  rel_add hCB hBA := (matrix_distance_axioms ω T f).rel_add ((subspace_order_iso_1 ω T _).monotone hCB) ((subspace_order_iso_1 ω T _).monotone hBA)
  rel_map t A B := by
    rw [submodule_pair_measure, submodule_pair_measure, subspace_distance_2, subspace_distance_2, map_sup, expand_submodule_sup, block_image_expand, block_matrix_expand, block_matrix_image, subspace_pullback, T.rel_map]

def relative_measure_of_degree (f : ℕ) : RelativeSubmoduleMeasure O := RelativeSubmoduleMeasure.reindex_bounded_family (standard_matrix_model ω T) (submodule_pair_measure ω T f) (weighted_subobject_distance_axioms ω T f)

theorem restrict_scalars_map_eq_map (t : Matrix κ' κ ℤ) (S : Submodule O (κ → WeightedAutomorphyFactor ω T.W)) :
    (S.map (arithmeticAction_1 (WeightedAutomorphyFactor ω T.W) (toPol_101 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (arithmeticAction_1 (WeightedAutomorphyFactor ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmetic_action_coe_matrix]

theorem restrict_scalars_comap_eq_comap (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → WeightedAutomorphyFactor ω T.W)) :
    (S.comap (arithmeticAction_1 (WeightedAutomorphyFactor ω T.W) (toPol_101 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (arithmeticAction_1 (WeightedAutomorphyFactor ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmetic_action_coe_matrix]

theorem submodule_map_eq (t : Matrix κ' κ ℤ) (A : (standard_matrix_model ω T).Sub κ) :
    subspace_order_iso_1 ω T κ' (A.map (toPol_101 t)) = (subspace_order_iso_1 ω T κ A).map t :=
  Subtype.ext (restrict_scalars_map_eq_map ω T t A.1)

theorem submodule_pullback_eq (t : Matrix κ' κ ℤ) (B : (standard_matrix_model ω T).Sub κ') :
    subspace_order_iso_1 ω T κ (B.exi_108 (toPol_101 t)) = (subspace_order_iso_1 ω T κ' B).exi_108 t :=
  Subtype.ext (restrict_scalars_comap_eq_comap ω T t B.1)

theorem submodule_sum_eq (A : (standard_matrix_model ω T).Sub κ) (B : (standard_matrix_model ω T).Sub κ') :
    subspace_order_iso_1 ω T (κ ⊕ κ') (A.sum_index_submodule B) = (subspace_order_iso_1 ω T κ A).sum_index_submodule (subspace_order_iso_1 ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end com_125.Field
