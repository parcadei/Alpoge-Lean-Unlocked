module

public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}
open int_102 int_102.Sub

theorem trunc_apply_1 (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction_1 M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [binary_map_apply_eq_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem companion_action_prepends_zero (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [binary_map_apply_eq_sum]
  simp only [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

def matrix_sequence_measure (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data g q ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin q => X i)

theorem matrix_sequence_measure_zero (X : ℕ → M.Sub Unit) : 𝔟.matrix_sequence_measure g 0 X = 0 := by
  rw [matrix_sequence_measure, sub_eq_of_is_empty (_ ⊓ _) ⊥, Fin_101.bottom_weight_eq_zero]

theorem matrix_sequence_measure_succ (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrix_sequence_measure g (q + 1) X = 𝔟.matrix_sequence_measure g q X + 𝔟.exi_111 := by
  have pre : (deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => X i) = (deriv_eq_sum_of_weighted_sum fun i : Fin q => X i).exi_108 (trunc K q (q + 1)) := by
    refine ext_apply_of_mem fun x => ?_
    simp only [Sub.mem_matrix_preimage_iff, mem_coordinate_product_iff, trunc_apply_1, Fin.forall_fin_succ', Fin.val_last, h, Sub.subfield_condition_top, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have exists_int_of_linear_tests := Fin_101.weight_eq_map_add_inf_ker (trunc K q (q + 1)) (𝔟.exists_glued_residue_data g (q + 1))
  rw [𝔟.map_trunc_residue_data hg q.le_succ, 𝔟.rank_glued_eq_mul hg, 𝔟.rank_glued_eq_mul hg] at exists_int_of_linear_tests
  rw [matrix_sequence_measure, matrix_sequence_measure, Fin_101.weight_eq_map_add_inf_ker (trunc K q (q + 1)), pre, map_inf_comap, 𝔟.map_trunc_residue_data hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.monotone_setoid_comap _ bot_le)]
  push_cast at exists_int_of_linear_tests
  linarith

theorem matrix_measure_shift (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrix_sequence_measure g (q + 1) X = 𝔟.matrix_sequence_measure g q fun i => X (i + 1) := by
  rw [matrix_sequence_measure, matrix_sequence_measure, ← Fin_101.subspace_bound_of_trivial_kernel (polynomial_matrix_map_bound (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.monomial_shift_residue hg q 1, inf_comm (Sub.exi_108 _ _), map_inf_comap, inf_comm]
  congr 2
  refine ext_apply_of_mem fun x => ?_
  simp only [Sub.variable_pow_eq_sum_iff_map, mem_coordinate_product_iff, companion_action_prepends_zero, Fin.forall_fin_succ, Fin.val_zero, h, Sub.mem_bot_of_empty_variables, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem sequence_measure_add_of_eventually_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrix_sequence_measure g (q + n) X = 𝔟.matrix_sequence_measure g q X + n * 𝔟.exi_111 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.matrix_sequence_measure_succ hg (h _ (by omega)), ih]; push_cast; ring

theorem sequence_measure_shift (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrix_sequence_measure g (q + n) X = 𝔟.matrix_sequence_measure g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.matrix_measure_shift hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem congruence_measure_one (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrix_sequence_measure g 1 X = Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, arithmeticAction_1 M.W (exists_geometric_bound_of_generators K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [binary_map_apply_eq_sum, exists_geometric_bound_of_generators]
  have ker : int_102.Sub.exi_108 (M := M.toint_102) (exists_geometric_bound_of_generators K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.mem_matrix_preimage_iff, co] at hx
    exact Sub.mem_bot_of_empty_variables.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.mem_bot_of_empty_variables.1 hx) ())
  rw [matrix_sequence_measure, ← Fin_101.subspace_bound_of_trivial_kernel ker, ← 𝔟.matrix_coordinate_fiber_eq hg, ← map_inf_comap]
  congr 3
  exact ext_apply_of_mem fun x => by simp [mem_coordinate_product_iff, co]

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
