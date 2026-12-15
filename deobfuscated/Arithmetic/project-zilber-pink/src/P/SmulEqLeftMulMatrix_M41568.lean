module
public import P.PadicComplexValuation_M73159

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

def matrix_action_hom (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := arithmeticAction_1 W t
  map_one' := arithmetic_action_one_eq_id
  map_mul' s t := arithmetic_action_mul_1 s t
  map_zero' := arithmetic_action_zero
  map_add' s t := arithmetic_action_add s t
  commutes' r := by
    show arithmeticAction_1 W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, arithmetic_action_smul, arithmetic_action_one_eq_id]
    rfl

def basis_coordinate_space (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (basis_coordinate_space b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (basis_coordinate_space b W) := inferInstanceAs (Module ℚ (D → W))

def basis_scalar_action : L →+* Module.End ℚ (basis_coordinate_space b W) :=
  ((matrix_action_hom (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (basis_coordinate_space b W) := Module.compHom (basis_coordinate_space b W) (basis_scalar_action b W)

variable {W}

theorem smul_eq_left_mul_matrix (a : L) (y : basis_coordinate_space b W) :
    a • y = (arithmeticAction_1 W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (basis_coordinate_space b W) where
  smul_assoc q a y := by
    show arithmeticAction_1 W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • arithmeticAction_1 W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact matrix_action_smul (W := W) q _ (y : D → W)

variable (W) in
def exists_arithmetic_threshold (κ : Type) : (κ → basis_coordinate_space b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatten_basis_coordinates_apply {κ : Type} (x : κ → basis_coordinate_space b W) (k : κ) (c : D) :
    exists_arithmetic_threshold b W κ x (k, c) = (x k : D → W) c := rfl

theorem basis_coordinate_sum_apply {ι : Type} (s : Finset ι) (f : ι → basis_coordinate_space b W) (c : D) :
    ((∑ i ∈ s, f i : basis_coordinate_space b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem arithmetic_threshold_base_change {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → basis_coordinate_space b W) :
    exists_arithmetic_threshold b W κ' (arithmeticAction_1 (basis_coordinate_space b W) t x) = arithmeticAction_1 W (derivation_frame_base_change b t) (exists_arithmetic_threshold b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [flatten_basis_coordinates_apply, binary_map_apply_eq_sum, binary_map_apply_eq_sum, Fintype.sum_prod_type, basis_coordinate_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem scalar_matrix_action {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → basis_coordinate_space b W) :
    arithmeticAction_1 (basis_coordinate_space b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [matrix_action_smul, one_matrix_action]

def restrict_scalars_submodule {κ : Type} (S : Submodule L (κ → basis_coordinate_space b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (exists_arithmetic_threshold b W κ : (κ → basis_coordinate_space b W) →ₗ[ℚ] (κ × D → W))

theorem mem_reindexed_submodule_iff {κ : Type} {S : Submodule L (κ → basis_coordinate_space b W)} {y : κ × D → W} :
    y ∈ restrict_scalars_submodule b S ↔ (exists_arithmetic_threshold b W κ).symm y ∈ S := by
  rw [restrict_scalars_submodule, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem restrict_scalars_le_iff {κ : Type} {S T : Submodule L (κ → basis_coordinate_space b W)} :
    restrict_scalars_submodule b S ≤ restrict_scalars_submodule b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : exists_arithmetic_threshold b W κ x ∈ restrict_scalars_submodule b S := by
      rw [mem_reindexed_submodule_iff, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [mem_reindexed_submodule_iff, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [mem_reindexed_submodule_iff] at hy ⊢
    exact h hy

theorem restrict_scalars_inf {κ : Type} (S T : Submodule L (κ → basis_coordinate_space b W)) :
    restrict_scalars_submodule b (S ⊓ T) = restrict_scalars_submodule b S ⊓ restrict_scalars_submodule b T := by
  ext y
  simp only [Submodule.mem_inf, mem_reindexed_submodule_iff]

theorem restrict_scalars_sup {κ : Type} (S T : Submodule L (κ → basis_coordinate_space b W)) :
    restrict_scalars_submodule b (S ⊔ T) = restrict_scalars_submodule b S ⊔ restrict_scalars_submodule b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → basis_coordinate_space b W)) S T
  rw [restrict_scalars_submodule, restrict_scalars_submodule, restrict_scalars_submodule, h, Submodule.map_sup]

theorem restrict_scalars_bot {κ : Type} : restrict_scalars_submodule b (⊥ : Submodule L (κ → basis_coordinate_space b W)) = ⊥ := by
  ext y
  rw [mem_reindexed_submodule_iff, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem restrict_scalars_top {κ : Type} : restrict_scalars_submodule b (⊤ : Submodule L (κ → basis_coordinate_space b W)) = ⊤ := by
  ext y
  simp only [mem_reindexed_submodule_iff, Submodule.mem_top]

theorem restrict_scalars_map_action_1 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → basis_coordinate_space b W)) :
    restrict_scalars_submodule b (S.map (arithmeticAction_1 (basis_coordinate_space b W) t)) = (restrict_scalars_submodule b S).map (arithmeticAction_1 W (derivation_frame_base_change b t)) := by
  ext y
  rw [mem_reindexed_submodule_iff, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨exists_arithmetic_threshold b W κ x, ?_, ?_⟩
    · rw [mem_reindexed_submodule_iff, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← arithmetic_threshold_base_change, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [mem_reindexed_submodule_iff] at hz
    refine ⟨(exists_arithmetic_threshold b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, arithmetic_threshold_base_change, LinearEquiv.apply_symm_apply]

theorem restrict_scalars_comap {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → basis_coordinate_space b W)) :
    restrict_scalars_submodule b (S.comap (arithmeticAction_1 (basis_coordinate_space b W) t)) = (restrict_scalars_submodule b S).comap (arithmeticAction_1 W (derivation_frame_base_change b t)) := by
  ext y
  rw [mem_reindexed_submodule_iff, Submodule.mem_comap, Submodule.mem_comap, mem_reindexed_submodule_iff]
  have h : (exists_arithmetic_threshold b W κ').symm (arithmeticAction_1 W (derivation_frame_base_change b t) y) = arithmeticAction_1 (basis_coordinate_space b W) t ((exists_arithmetic_threshold b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, arithmetic_threshold_base_change, LinearEquiv.apply_symm_apply]
  rw [h]

def lift_stable_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction_1 W (derivation_frame_base_change b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → basis_coordinate_space b W) where
  carrier := {x | exists_arithmetic_threshold b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show exists_arithmetic_threshold b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show exists_arithmetic_threshold b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show exists_arithmetic_threshold b W κ (a • x) ∈ S
    rw [← scalar_matrix_action, arithmetic_threshold_base_change]
    exact h a (Submodule.mem_map_of_mem hx)

theorem restrict_scalars_lift_stable_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction_1 W (derivation_frame_base_change b (a • (1 : Matrix κ κ L)))) ≤ S) : restrict_scalars_submodule b (lift_stable_submodule b S h) = S := by
  ext y
  rw [mem_reindexed_submodule_iff]
  show exists_arithmetic_threshold b W κ ((exists_arithmetic_threshold b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end ArithmeticMatrices

end com_125.Field
