module

public import P.ArithmeticAction_M97218
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace FiniteMatrixOperators.DisjointConjugateSupports

open Matrix

def smooth_mollifier_commutator_deriv_bound {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem bordered_matrix_zero_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    smooth_mollifier_commutator_deriv_bound a u v B 0 0 = a := by simp [smooth_mollifier_commutator_deriv_bound]

@[simp] theorem bordered_matrix_zero_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    smooth_mollifier_commutator_deriv_bound a u v B 0 j.succ = u j := by simp [smooth_mollifier_commutator_deriv_bound]

@[simp] theorem bordered_matrix_succ_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    smooth_mollifier_commutator_deriv_bound a u v B i.succ 0 = v i := by simp [smooth_mollifier_commutator_deriv_bound]

@[simp] theorem border_entry_succ_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    smooth_mollifier_commutator_deriv_bound a u v B i.succ j.succ = B i j := by simp [smooth_mollifier_commutator_deriv_bound]

theorem matrix_ext_by_blocks {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h_loc_19828 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h_loc_19828
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem bordered_matrix_submatrix_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (smooth_mollifier_commutator_deriv_bound a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem transpose_border_matrix (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (smooth_mollifier_commutator_deriv_bound a u v B)ᵀ = smooth_mollifier_commutator_deriv_bound a v u Bᵀ := by
  apply matrix_ext_by_blocks <;> intros <;> simp

theorem weighted_subobject_derivation_eq {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (smooth_mollifier_commutator_deriv_bound a u v B).map f = smooth_mollifier_commutator_deriv_bound (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply matrix_ext_by_blocks <;> intros <;> simp

theorem bordered_matrix_mul [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    smooth_mollifier_commutator_deriv_bound a u v B * smooth_mollifier_commutator_deriv_bound a' u' v' B' =
      smooth_mollifier_commutator_deriv_bound (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply matrix_ext_by_blocks <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_block_upper_triangular [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (smooth_mollifier_commutator_deriv_bound a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem one_eq_bordered_matrix [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = smooth_mollifier_commutator_deriv_bound 1 0 0 1 := by
  apply matrix_ext_by_blocks
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem diagonal_cons_eq_bordered [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = smooth_mollifier_commutator_deriv_bound y 0 0 (diagonal d) := by
  apply matrix_ext_by_blocks
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem det_map_int_real {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem map_int_real_matrix_mul {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem congr_mul_1 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, map_int_real_matrix_mul, transpose_mul, Matrix.mul_assoc]

theorem pos_def_congruence {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem pos_def_congr_of_is_unit_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have dif_105 : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [det_map_int_real]; simpa using hU.map (Int.castRingHom ℝ)
  exact pos_def_congruence dif_105 hY

def finite_type_of_open_fiber_point {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem congruence_diagonal_eq_quadratic_form {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = finite_type_of_open_fiber_point Y (fun k => U k i) := by
  simp only [congr, finite_type_of_open_fiber_point, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem exists_pos_quadratic_lower_bound_1 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, stable_subspace_of_commuting_span⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have h_loc_21220 : ‖x0‖ = 1 := by simpa using hx0
    have h_ne_zero_167 : x0 ≠ 0 := fun h => by simp [h] at h_loc_21220
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos h_ne_zero_167
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp stable_subspace_of_commuting_span _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem exists_unimodular_min_first_entry {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, h_loc_22842⟩ := exists_pos_quadratic_lower_bound_1 Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ finite_type_of_open_fiber_point Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (h_loc_22842 _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have abv_100 : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp abv_100
  have eva_108 : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, congruence_diagonal_eq_quadratic_form]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, h_lt_297⟩, h_arg_9328⟩ := Set.exists_min_image s (finite_type_of_open_fiber_point Y) hfin eva_108
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [congruence_diagonal_eq_quadratic_form, congruence_diagonal_eq_quadratic_form]
  by_cases h : finite_type_of_open_fiber_point Y (fun k => U' k 0) ≤ B
  · exact h_arg_9328 _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def pos_def_reduced_triangular_decomposition (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem matrix_reduction_zero : pos_def_reduced_triangular_decomposition 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem unitriangular_congr_first_diagonal {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem matrix_reduction_succ (g : ℕ) (ih : pos_def_reduced_triangular_decomposition g) : pos_def_reduced_triangular_decomposition (g + 1) := by
  intro Y hY
  obtain ⟨threshold_subspace_1, h_loc_10578, stable_subspace_of_commuting_span⟩ := exists_unimodular_min_first_entry Y hY
  obtain ⟨AnalyticPolynomials_1, h_arg_4903⟩ : ∃ AnalyticPolynomials_1, AnalyticPolynomials_1 = congr threshold_subspace_1 Y := ⟨_, rfl⟩
  have h_le_6454 : AnalyticPolynomials_1.PosDef := by rw [h_arg_4903]; exact pos_def_congr_of_is_unit_det threshold_subspace_1 h_loc_10578 hY
  obtain ⟨y, h_arg_14383⟩ : ∃ y, y = AnalyticPolynomials_1 0 0 := ⟨_, rfl⟩
  obtain ⟨r, h_arg_1849⟩ : ∃ r : Fin g → ℝ, r = fun j => AnalyticPolynomials_1 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, h_arg_13751⟩ : ∃ T, T = AnalyticPolynomials_1.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [h_arg_14383]; exact h_le_6454.diag_pos
  have hsym : ∀ i j, AnalyticPolynomials_1 j i = AnalyticPolynomials_1 i j := fun i j => by simpa using h_le_6454.isHermitian.apply i j
  have h_loc_23848 : AnalyticPolynomials_1 = smooth_mollifier_commutator_deriv_bound y r r T := by
    apply matrix_ext_by_blocks
    · simp [h_arg_14383]
    · intro j; simp [h_arg_1849]
    · intro i; simp [h_arg_1849, hsym 0 i.succ]
    · intro i j; simp [h_arg_13751]
  obtain ⟨S, h_arg_6805⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have h_loc_20798 : (smooth_mollifier_commutator_deriv_bound 1 (-(y⁻¹ • r)) 0 1)ᵀ * AnalyticPolynomials_1 * smooth_mollifier_commutator_deriv_bound 1 (-(y⁻¹ • r)) 0 1 = smooth_mollifier_commutator_deriv_bound y 0 0 S := by
    rw [h_loc_23848, transpose_border_matrix, bordered_matrix_mul, bordered_matrix_mul]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [h_arg_6805]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have h_loc_3460 : (smooth_mollifier_commutator_deriv_bound y 0 0 S).PosDef := by
    rw [← h_loc_20798]
    refine pos_def_congruence ?_ h_le_6454
    rw [det_block_upper_triangular, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using h_loc_3460.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', h_loc_11316, h_loc_19457, h_le_1316, h_loc_3611, h_arg_13617, h_mem_2400⟩ := ih S hS
  obtain ⟨is_projective_tensor_power, hVr⟩ : ∃ is_projective_tensor_power, is_projective_tensor_power = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* is_projective_tensor_power := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, trace_bound_of_entry_bounds⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, h_arg_13580⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [h_arg_13580, trace_bound_of_entry_bounds, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = smooth_mollifier_commutator_deriv_bound 1 t 0 V := ⟨_, rfl⟩
  have h_loc_11904 : IsUnit W.det := by rw [hW, det_block_upper_triangular, one_mul]; exact hV
  have h_loc_7886 : IsUnit (threshold_subspace_1 * W).det := by rw [det_mul]; exact h_loc_10578.mul h_loc_11904
  have hWr : W.map ((↑) : ℤ → ℝ) = smooth_mollifier_commutator_deriv_bound 1 tr 0 is_projective_tensor_power := by
    rw [hW, hVr, trace_bound_of_entry_bounds]
    apply matrix_ext_by_blocks <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = smooth_mollifier_commutator_deriv_bound 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = is_projective_tensor_powerᵀ * T * is_projective_tensor_power - vecMulVec (y⁻¹ • w) w := by
    rw [← h_mem_2400, congr, ← hVr, h_arg_6805, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h_loc_15115 : Nᵀ * diagonal d * N = smooth_mollifier_commutator_deriv_bound y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, diagonal_cons_eq_bordered, transpose_border_matrix, bordered_matrix_mul, bordered_matrix_mul]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have h_loc_5482 : congr (threshold_subspace_1 * W) Y = Nᵀ * diagonal d * N := by
    rw [congr_mul_1, ← h_arg_4903, h_loc_15115]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * AnalyticPolynomials_1 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, h_loc_23848, transpose_border_matrix, bordered_matrix_mul, bordered_matrix_mul, hQ]
    have h_loc_16518 : y • n = y • tr + w := by rw [h_arg_13580, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [h_loc_16518, hw]; simp
    · rw [h_loc_16518, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, h_arg_13580]
      field_simp
      ring
  refine ⟨threshold_subspace_1 * W, h_loc_7886, N, d, ?_, ?_, ?_, ?_, ?_, h_loc_5482⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, h_loc_11316]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, border_entry_succ_succ]; exact h_loc_19457 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, bordered_matrix_zero_succ]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, border_entry_succ_succ]; exact h_le_1316 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using h_loc_3611 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr threshold_subspace_1 Y 0 0 ≤ congr (threshold_subspace_1 * W) Y j.succ j.succ := by
        have h := stable_subspace_of_commuting_span ((threshold_subspace_1 * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) h_loc_7886)
        rw [congruence_diagonal_eq_quadratic_form, congruence_diagonal_eq_quadratic_form]      at h
        rw [congruence_diagonal_eq_quadratic_form, congruence_diagonal_eq_quadratic_form]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← h_arg_4903, ← h_arg_14383, h_loc_5482, h_loc_15115, border_entry_succ_succ, Matrix.add_apply, vecMulVec_apply,
        unitriangular_congr_first_diagonal N' d' h_loc_11316 h_loc_19457 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have h_loc_17129 := h_loc_3611 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact h_arg_13617 i j (by simpa [Fin.val_succ] using hij)

theorem exists_reduced_triangular_decomposition_1 : pos_def_congruence_reduction := by
  intro g
  induction g with
  | zero => exact matrix_reduction_zero
  | succ g ih => exact matrix_reduction_succ g ih

end FiniteMatrixOperators.DisjointConjugateSupports
