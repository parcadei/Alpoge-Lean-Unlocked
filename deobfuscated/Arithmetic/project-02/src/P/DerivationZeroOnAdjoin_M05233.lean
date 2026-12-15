module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

variable {K : Type} [Field K] [CharZero K]

def derivation_eval_linear_map (x : K) : Derivation ℚ K K →ₗ[K] K where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem derivation_pairing_apply (x : K) (D : Derivation ℚ K K) : derivation_eval_linear_map x D = D x := rfl

def derivation_coordinate_span {n : ℕ} (D : Fin n → Derivation ℚ K K) {ι : Type} (x : ι → K) :
    Submodule K (Fin n → K) where
  carrier := {u | ∀ i, ∑ p, u p * D p (x i) = 0}
  add_mem' {u v} hu wed_100 i := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
    rw [hu i, wed_100 i, add_zero]
  zero_mem' i := by simp
  smul_mem' c u hu i := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
    rw [hu i, mul_zero]

theorem mem_kernel_iff_sum_eq_zero {n : ℕ} {D : Fin n → Derivation ℚ K K} {ι : Type} {x : ι → K}
    {u : Fin n → K} : u ∈ derivation_coordinate_span D x ↔ ∀ i, ∑ p, u p * D p (x i) = 0 := Iff.rfl

private def constant_field (D : Derivation ℚ K K) : IntermediateField ℚ K where
  carrier := {y | D y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, hx, smul_zero]

private theorem mem_constant_field_iff {D : Derivation ℚ K K} {y : K} : y ∈ constant_field D ↔ D y = 0 :=
  Iff.rfl

private theorem det_mem_constant_field (D : Derivation ℚ K K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, M i j ∈ constant_field D) : M.det ∈ constant_field D := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hM _ _) _

theorem derivation_zero_on_adjoin_1 (D : Derivation ℚ K K) {s : Set K}
    (hs : ∀ x ∈ s, D x = 0) {y : K} (hy : y ∈ IntermediateField.adjoin ℚ s) : D y = 0 :=
  mem_constant_field_iff.1 <| (IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx) hy

theorem derivation_det_eq_zero (D : Derivation ℚ K K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, D (M i j) = 0) : D M.det = 0 :=
  det_mem_constant_field D M hM

theorem derivation_left_inverse_eq_zero (D : Derivation ℚ K K) {n : ℕ}
    {γ H : Matrix (Fin n) (Fin n) K} (h : γ * H = 1) (hH : ∀ i j, D (H i j) = 0) (i j : Fin n) :
    D (γ i j) = 0 := by
  rw [← Matrix.inv_eq_left_inv h, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', ← mem_constant_field_iff]
  refine mul_mem (inv_mem (det_mem_constant_field D H hH)) ?_
  rw [Matrix.adjugate_apply]
  refine det_mem_constant_field D _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact hH k l

end Corollaries_1.GeneratedCotangent_1
