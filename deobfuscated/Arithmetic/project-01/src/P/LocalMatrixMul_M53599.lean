import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace elimination_polynomial_at_none

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem valuation_matrix_mul_le_one {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem local_matrix_mul {U V : Matrix (Fin n) (Fin n) F} (hU : local_matrix_condition_2 w U)
    (hV : local_matrix_condition_2 w V) : local_matrix_condition_2 w (U * V) :=
  ⟨valuation_matrix_mul_le_one w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem local_matrix_perm (σ : Equiv.Perm (Fin n)) :
    local_matrix_condition_2 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrix_of_coefficients (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def square_matrix_of_coefficients (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem local_condition_of_integral_entries (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    local_matrix_condition_2 w (matrix_of_coefficients c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrix_of_coefficients, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrix_of_coefficients]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrix_of_coefficients, hij'.ne, hj]

theorem local_condition_coefficient_matrix (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    local_matrix_condition_2 w (square_matrix_of_coefficients c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [square_matrix_of_coefficients, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [square_matrix_of_coefficients]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [square_matrix_of_coefficients, hij'.ne', hi]

theorem local_matrix_one : local_matrix_condition_2 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem valuation_mul_div_le_one {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem schur_border_reduction (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrix_of_coefficients (fun i => -(C i 0 / C 0 0)) * C * square_matrix_of_coefficients (fun k => -(C 0 k / C 0 0)) =
      border_matrix (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrix_of_coefficients, square_matrix_of_coefficients, border_matrix,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end elimination_polynomial_at_none

open elimination_polynomial_at_none in
theorem exists_local_border_matrix_reduction : elimination_polynomial_at_none := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, local_matrix_one w, local_matrix_one w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [border_matrix, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with h_loc_13171
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [h_loc_13171, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have analytic_geometry : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have h_le_3171 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, analytic_geometry]; exact hmax (σ i, τ k)
  have h_mem_1497 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := analytic_geometry ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (h_le_3171 i k) (apply_nonneg w _)
  refine ⟨matrix_of_coefficients (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * square_matrix_of_coefficients (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    local_matrix_mul w (local_condition_of_integral_entries w _ fun i => hquot i 0) (local_matrix_perm w σ),
    local_matrix_mul w (local_matrix_perm w τ) (local_condition_coefficient_matrix w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← schur_border_reduction C hp, h_loc_13171]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (h_mem_1497 _ _) ?_)
    rw [map_neg_eq_map]
    exact valuation_mul_div_le_one w (h_mem_1497 _ _) (h_le_3171 _ _)

end w_arith.FixedDegree_1
