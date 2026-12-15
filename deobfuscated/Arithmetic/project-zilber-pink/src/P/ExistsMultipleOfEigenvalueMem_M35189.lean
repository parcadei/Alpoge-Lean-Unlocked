module
public import P.SmulEqLeftMulMatrix_M41568

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

namespace ArithmeticMatrices

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : DenseRationalPlaceSystem)

def exists_multiple_of_eigenvalue_mem (κ : Type) : Set (Submodule L (κ → basis_coordinate_space b A.M.W)) := {S | restrict_scalars_submodule b S ∈ A.M.D (κ × D)}

theorem expanded_subspace_axioms : SubmoduleFamilyAxioms L (basis_coordinate_space b A.M.W) (exists_multiple_of_eigenvalue_mem b A) where
  bot_mem κ _ := by
    show restrict_scalars_submodule b ⊥ ∈ A.M.D (κ × D)
    rw [restrict_scalars_bot]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show restrict_scalars_submodule b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [restrict_scalars_inf]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show restrict_scalars_submodule b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [restrict_scalars_sup]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show restrict_scalars_submodule b (S.map (arithmeticAction_1 (basis_coordinate_space b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [restrict_scalars_map_action_1]; exact A.M.map_mem _ hS
  mem_comap_of_mem_fixed := by
    intro κ κ' _ _ t S hS
    show restrict_scalars_submodule b (S.comap (arithmeticAction_1 (basis_coordinate_space b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [restrict_scalars_comap]; exact A.M.mem_comap_of_mem_fixed _ hS

def standard_subspace_system : int_102.{0} L := int_102.reindex_bounded_family (basis_coordinate_space b A.M.W) (exists_multiple_of_eigenvalue_mem b A) (expanded_subspace_axioms b A)

def expand_subspace {κ : Type} (S : (standard_subspace_system b A).Sub κ) : A.M.Sub (κ × D) := ⟨restrict_scalars_submodule b S.1, S.2⟩

variable {b A}

theorem expand_subspace_le_iff {κ : Type} [Fintype κ] {S T : (standard_subspace_system b A).Sub κ} : expand_subspace b A S ≤ expand_subspace b A T ↔ S ≤ T :=
  restrict_scalars_le_iff b

theorem injective_expand_subspace {κ : Type} [Fintype κ] : Function.Injective (expand_subspace b A (κ := κ)) := fun _ _ h =>
  le_antisymm (expand_subspace_le_iff.1 h.le) (expand_subspace_le_iff.1 h.ge)

theorem expand_subspace_inf {κ : Type} [Fintype κ] (S T : (standard_subspace_system b A).Sub κ) :
    expand_subspace b A (S ⊓ T) = expand_subspace b A S ⊓ expand_subspace b A T := Subtype.ext (restrict_scalars_inf b S.1 T.1)

theorem expand_subspace_sup {κ : Type} [Fintype κ] (S T : (standard_subspace_system b A).Sub κ) :
    expand_subspace b A (S ⊔ T) = expand_subspace b A S ⊔ expand_subspace b A T := Subtype.ext (restrict_scalars_sup b S.1 T.1)

theorem expand_subspace_bot {κ : Type} [Fintype κ] : expand_subspace b A (⊥ : (standard_subspace_system b A).Sub κ) = ⊥ :=
  Subtype.ext (restrict_scalars_bot b)

theorem expand_subspace_top {κ : Type} [Fintype κ] : expand_subspace b A (⊤ : (standard_subspace_system b A).Sub κ) = ⊤ :=
  Subtype.ext (restrict_scalars_top b)

theorem expand_subspace_map {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (standard_subspace_system b A).Sub κ) :
    expand_subspace b A (S.map t) = (expand_subspace b A S).map (derivation_frame_base_change b t) := Subtype.ext (restrict_scalars_map_action_1 b t S.1)

theorem expand_subspace_map_1 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (standard_subspace_system b A).Sub κ') :
    expand_subspace b A (S.exi_108 t) = (expand_subspace b A S).exi_108 (derivation_frame_base_change b t) := Subtype.ext (restrict_scalars_comap b t S.1)

theorem scalar_action_le_subspace {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → basis_coordinate_space b W)) :
    S.map (arithmeticAction_1 (basis_coordinate_space b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [scalar_matrix_action]
  exact S.smul_mem a hx

theorem map_scalar_matrix_le_1 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (standard_subspace_system b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  scalar_action_le_subspace a S.1

theorem uniform_test_expand_subspace {κ : Type} [Fintype κ] [DecidableEq κ] (S : (standard_subspace_system b A).Sub κ) :
    UniformTestBounds b A (expand_subspace b A S) := fun a => by
  rw [← expand_subspace_map]
  exact expand_subspace_le_iff.2 (map_scalar_matrix_le_1 a S)

theorem map_scalar_le_1 {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : UniformTestBounds b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (arithmeticAction_1 A.M.W (derivation_frame_base_change b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def standard_test_subspace {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : UniformTestBounds b A S) :
    (standard_subspace_system b A).Sub κ :=
  ⟨lift_stable_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (map_scalar_le_1 h),
    (congrArg (· ∈ A.M.D (κ × D)) (restrict_scalars_lift_stable_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (map_scalar_le_1 h))).mpr
      S.2⟩

theorem expand_subspace_reconstruction {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : UniformTestBounds b A S) :
    expand_subspace b A (standard_test_subspace S h) = S :=
  Subtype.ext (restrict_scalars_lift_stable_submodule b (S.1 : Submodule ℚ (κ × D → A.M.W)) (map_scalar_le_1 h))

variable (b A)

end ArithmeticMatrices

end com_125.Field
