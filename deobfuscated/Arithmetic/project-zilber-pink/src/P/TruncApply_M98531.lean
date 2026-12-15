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
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem companion_action_prepends_zero (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

def matrix_sequence_measure (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data g q ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin q => X i)

theorem matrix_sequence_measure_zero (X : ℕ → M.Sub Unit) : 𝔟.matrix_sequence_measure g 0 X = 0 := by
  rw [matrix_sequence_measure, int_102.Sub.sub_eq_of_is_empty (_ ⊓ _) ⊤, Fin_101.rank_top_eq_card]
  simp

theorem matrix_sequence_measure_succ (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrix_sequence_measure g (q + 1) X = 𝔟.matrix_sequence_measure g q X + 𝔟.exi_111 := by
  have hD : (deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => X i) =
      (deriv_eq_sum_of_weighted_sum fun i : Fin q => X i).exi_108 (trunc K q (q + 1)) := by
    refine int_102.Sub.ext_apply_of_mem fun x => ?_
    rw [int_102.Sub.mem_matrix_preimage_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Fin.forall_fin_succ']
    simp [trunc_apply_1, h]
    rfl
  have blo_104 := Fin_101.weight_eq_map_add_inf_ker (trunc K q (q + 1)) (𝔟.exists_glued_residue_data g (q + 1))
  rw [𝔟.map_trunc_residue_data hg q.le_succ, 𝔟.rank_glued_eq_mul hg, 𝔟.rank_glued_eq_mul hg] at blo_104
  unfold matrix_sequence_measure
  rw [hD, Fin_101.weight_eq_map_add_inf_ker (trunc K q (q + 1)) (𝔟.exists_glued_residue_data g (q + 1) ⊓ _), int_102.Sub.map_inf_comap,
    𝔟.map_trunc_residue_data hg q.le_succ, inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq]
  push_cast at blo_104
  linarith

theorem matrix_measure_shift (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrix_sequence_measure g (q + 1) X = 𝔟.matrix_sequence_measure g q fun i => X (i + 1) := by
  have hinj : int_102.Sub.exi_108 (rectangular_polynomial_matrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => int_102.Sub.mem_bot_of_empty_variables.2 <| funext fun i => by
      simpa only [companion_action_prepends_zero, Fin.cons_succ, Pi.zero_apply] using congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hx) i.succ
  have hD : (deriv_eq_sum_of_weighted_sum fun i : Fin q => X (i + 1)) =
      (deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => X i).exi_108 (rectangular_polynomial_matrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine int_102.Sub.ext_apply_of_mem fun x => ?_
    rw [int_102.Sub.mem_matrix_preimage_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, companion_action_prepends_zero, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => X i) ≤
      int_102.Sub.map (rectangular_polynomial_matrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, int_102.Sub.mem_bot_of_empty_variables] using (mem_coordinate_product_iff _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, int_102.Sub.subfield_condition_top _, by rw [companion_action_prepends_zero, ← h0, Fin.cons_self_tail]⟩
  unfold matrix_sequence_measure
  rw [hD, ← 𝔟.monomial_shift_residue hg q 1, ← int_102.Sub.comap_inf_1, ← Fin_101.subspace_bound_of_trivial_kernel hinj,
    int_102.Sub.map_inf_preimage_eq, inf_eq_right.2 (inf_le_right.trans hle)]

theorem sequence_measure_add_of_eventually_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrix_sequence_measure g (q + n) X = 𝔟.matrix_sequence_measure g q X + n * 𝔟.exi_111 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.matrix_sequence_measure_succ hg (h _ (by omega)), ih]
    push_cast
    ring

theorem sequence_measure_shift (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrix_sequence_measure g (q + n) X = 𝔟.matrix_sequence_measure g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.matrix_measure_shift hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem congruence_measure_one (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrix_sequence_measure g 1 X = Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : arithmeticAction_1 M.W (exists_geometric_bound_of_generators K 1 0) x = fun _ => x 0 := by
    funext u
    simp [binary_map_apply_eq_sum, exists_geometric_bound_of_generators]
  have hinj : int_102.Sub.exi_108 (exists_geometric_bound_of_generators K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    int_102.Sub.mem_bot_of_empty_variables.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hx) ())
  have hD : (deriv_eq_sum_of_weighted_sum fun i : Fin 1 => X i) = (X 0).exi_108 (exists_geometric_bound_of_generators K 1 0) :=
    int_102.Sub.ext_apply_of_mem fun x => by simp [mem_coordinate_product_iff, hact, Fin.forall_fin_one]
  unfold matrix_sequence_measure
  rw [← Fin_101.subspace_bound_of_trivial_kernel hinj, hD, int_102.Sub.map_inf_comap, 𝔟.matrix_coordinate_fiber_eq hg]

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
