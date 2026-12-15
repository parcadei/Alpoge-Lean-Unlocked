module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

def arithmeticAction_1 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def sum_index_submodule {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem binary_map_apply_eq_sum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction_1 W t x k = ∑ i, t k i • x i := rfl
theorem arithmetic_action_mul_1 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    arithmeticAction_1 W (s * t) = arithmeticAction_1 W s ∘ₗ arithmeticAction_1 W t := by
  ext1 x; funext m
  simp only [binary_map_apply_eq_sum, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem matrix_action_comp_1 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction_1 W s (arithmeticAction_1 W t x) = arithmeticAction_1 W (s * t) x := by rw [arithmetic_action_mul_1]; rfl
@[simp] theorem arithmetic_action_one_eq_id [Fintype ι] [DecidableEq ι] : arithmeticAction_1 W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum, Matrix.one_apply]
@[simp] theorem arithmetic_action_zero [Fintype ι] : arithmeticAction_1 W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum]
theorem arithmetic_action_add [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction_1 W (s + t) = arithmeticAction_1 W s + arithmeticAction_1 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum, add_smul, Finset.sum_add_distrib]
theorem arithmetic_action_neg [Fintype ι] (t : Matrix κ ι R) : arithmeticAction_1 W (-t) = -arithmeticAction_1 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum]
theorem arithmetic_action_sub [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction_1 W (s - t) = arithmeticAction_1 W s - arithmeticAction_1 W t := by
  rw [sub_eq_add_neg, arithmetic_action_add, arithmetic_action_neg, sub_eq_add_neg]
theorem arithmetic_action_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : arithmeticAction_1 W (c • t) = c • arithmeticAction_1 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum, Finset.smul_sum, mul_smul]
theorem zero_matrix_action [Fintype ι] (x : ι → W) : arithmeticAction_1 W (0 : Matrix κ ι R) x = 0 := by rw [arithmetic_action_zero]; rfl
theorem witt_action_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s + t) x = arithmeticAction_1 W s x + arithmeticAction_1 W t x := by
  rw [arithmetic_action_add]; rfl
theorem arithmetic_action_neg_1 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (-t) x = -arithmeticAction_1 W t x := by rw [arithmetic_action_neg]; rfl
theorem matrix_action_sub [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s - t) x = arithmeticAction_1 W s x - arithmeticAction_1 W t x := by
  rw [arithmetic_action_sub]; rfl
theorem matrix_action_smul [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (c • t) x = c • arithmeticAction_1 W t x := by
  rw [arithmetic_action_smul]; rfl
theorem one_matrix_action [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction_1 W (1 : Matrix ι ι R) x = x := by rw [arithmetic_action_one_eq_id]; rfl
theorem matrix_mul_action_eq_comp_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := (matrix_action_comp_1 s t x).symm
theorem arithmetic_action_from_rows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    arithmeticAction_1 W (Matrix.fromRows s t) x = Sum.elim (arithmeticAction_1 W s x) (arithmeticAction_1 W t x) := by
  funext k; cases k <;> simp [binary_map_apply_eq_sum]
theorem arithmetic_action_from_cols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction_1 W (Matrix.fromCols s t) x = arithmeticAction_1 W s (fun i => x (.inl i)) + arithmeticAction_1 W t fun k => x (.inr k) := by
  funext k; simp [binary_map_apply_eq_sum, Fintype.sum_sum_type]
theorem matrix_action_from_blocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : arithmeticAction_1 W (Matrix.fromBlocks a b c d) x =
      Sum.elim (arithmeticAction_1 W a (fun i => x (.inl i)) + arithmeticAction_1 W b fun k => x (.inr k))
        (arithmeticAction_1 W c (fun i => x (.inl i)) + arithmeticAction_1 W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [binary_map_apply_eq_sum, Fintype.sum_sum_type]
theorem arithmetic_action_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    arithmeticAction_1 W (t.submatrix f e) x = arithmeticAction_1 W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [binary_map_apply_eq_sum, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def complexity_select_option (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem selection_action_eq_precomposition [Fintype ι] (f : κ → ι) : arithmeticAction_1 W (complexity_select_option R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (f k) (fun i _ h => by simp [complexity_select_option, h]) (by simp)]
  simp [complexity_select_option, LinearMap.funLeft_apply]
theorem action_select_eq_comp [Fintype ι] (f : κ → ι) (x : ι → W) : arithmeticAction_1 W (complexity_select_option R f) x = x ∘ f := by
  rw [selection_action_eq_precomposition]; rfl
theorem selection_matrix_mul_1 [Fintype κ] (g : μ → κ) (f : κ → ι) : complexity_select_option R g * complexity_select_option R f = complexity_select_option R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [complexity_select_option, h]) (by simp)]
  simp [complexity_select_option]
theorem selection_complexity_id [DecidableEq ι] : complexity_select_option R (id : ι → ι) = 1 := by
  ext i j; simp [complexity_select_option, Matrix.one_apply, eq_comm]
theorem modular_condition_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (complexity_select_option R f).map φ = complexity_select_option S f := by
  ext k i; simp [complexity_select_option, apply_ite φ]
theorem mem_sum_index_submodule {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ sum_index_submodule A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end Ari_102
