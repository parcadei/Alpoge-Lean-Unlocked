import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

set_option linter.unusedSectionVars false
open Module Matrix int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def real_matrix_of_int_1 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def real_quadratic_form {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem real_matrix_of_int_mul_2 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) : real_matrix_of_int_1 (U * W) = real_matrix_of_int_1 U * real_matrix_of_int_1 W := by
  ext i j
  simp [real_matrix_of_int_1, Matrix.mul_apply]

theorem real_quadratic_form_transpose_mul_mul {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    real_quadratic_form (Aᵀ * Y * A) x = real_quadratic_form Y (A *ᵥ x) := by
  unfold real_quadratic_form
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem quadratic_form_single_one {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    real_quadratic_form Y (Pi.single i 1) = Y i i := by
  simp [real_quadratic_form]

def matrix_lower_bound {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ Pi.single i 1)

def upper_bordered_matrix (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem is_unit_block_triangular_extension (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) : IsUnit (upper_bordered_matrix s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (upper_bordered_matrix s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [upper_bordered_matrix]
  rw [e]
  simpa [upper_bordered_matrix] using w

theorem block_triangular_mul_vec_cons (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g → ℝ) :
    real_matrix_of_int_1 (upper_bordered_matrix s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (real_matrix_of_int_1 W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [real_matrix_of_int_1, upper_bordered_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def matrix_border_vector (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def principal_submatrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (matrix_border_vector Y) (matrix_border_vector Y)

theorem schur_complement_is_symm {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) : (principal_submatrix Y).IsSymm := by
  ext i j
  simp [principal_submatrix, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem quadratic_form_cons_complete_square {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) : real_quadratic_form Y (Fin.cons a y) = Y 0 0 * (a + matrix_border_vector Y ⬝ᵥ y) ^ 2 + real_quadratic_form (principal_submatrix Y) y := by
  have e₁ : real_quadratic_form (principal_submatrix Y) y = real_quadratic_form (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 * (matrix_border_vector Y ⬝ᵥ y) ^ 2 := by
    unfold real_quadratic_form principal_submatrix
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (matrix_border_vector Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (matrix_border_vector Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct matrix_border_vector
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : real_quadratic_form Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      real_quadratic_form (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [real_quadratic_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem exists_unimodular_reduction {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + real_quadratic_form (principal_submatrix Y) (real_matrix_of_int_1 W *ᵥ y) := by
  refine ⟨upper_bordered_matrix (fun j => -round ((matrix_border_vector Y ᵥ* real_matrix_of_int_1 W) j)) W,
    (fun j => ((-round ((matrix_border_vector Y ᵥ* real_matrix_of_int_1 W) j) : ℤ) : ℝ)) + matrix_border_vector Y ᵥ* real_matrix_of_int_1 W, is_unit_block_triangular_extension _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((matrix_border_vector Y ᵥ* real_matrix_of_int_1 W) j)
    simpa [sub_eq_neg_add] using this
  · rw [block_triangular_mul_vec_cons, quadratic_form_cons_complete_square s m, add_dotProduct, Matrix.dotProduct_mulVec, add_assoc]

theorem sq_dot_product_le_of_abs_le_half {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem unimodular_reduction_succ (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → matrix_lower_bound Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ) (h : matrix_lower_bound Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : matrix_lower_bound (principal_submatrix Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := exists_unimodular_reduction s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (schur_complement_is_symm s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := exists_unimodular_reduction s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := sq_dot_product_le_of_abs_le_half ht y
  have frame_residual : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have card_common_zeros_le_of_not_dvd : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize real_quadratic_form (principal_submatrix Y) (real_matrix_of_int_1 W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le frame_residual]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have constantZero_1 : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right card_common_zeros_le_of_not_dvd q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E constantZero_1
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem exists_unimodular_quadratic_lower_bound (g : ℕ) : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → matrix_lower_bound Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [real_quadratic_form, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : matrix_lower_bound Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : real_matrix_of_int_1 U₁ *ᵥ Pi.single 0 1 = real_matrix_of_int_1 U *ᵥ Pi.single i 1 := by
      funext j
      simp [real_matrix_of_int_1, U₁]
    have e₀ : ((real_matrix_of_int_1 U₁)ᵀ * Y * real_matrix_of_int_1 U₁) 0 0 = real_quadratic_form Y (real_matrix_of_int_1 U *ᵥ Pi.single i 1) := by
      rw [← e, ← real_quadratic_form_transpose_mul_mul, quadratic_form_single_one]
    have s₁ : ((real_matrix_of_int_1 U₁)ᵀ * Y * real_matrix_of_int_1 U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
    have h₁ : matrix_lower_bound ((real_matrix_of_int_1 U₁)ᵀ * Y * real_matrix_of_int_1 U₁) (sInf S) := fun W w j => by
      rw [real_quadratic_form_transpose_mul_mul, Matrix.mulVec_mulVec, ← real_matrix_of_int_mul_2]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := unimodular_reduction_succ ih s₁ (p.trans_le l) h₁ (by rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [real_quadratic_form_transpose_mul_mul, Matrix.mulVec_mulVec, ← real_matrix_of_int_mul_2] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem exists_unimodular_congr_lower_bound_of_diag (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm) (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ x := by
  obtain ⟨U, u, k⟩ := exists_unimodular_quadratic_lower_bound g Y s μ m fun U u i => by
    rw [← real_quadratic_form_transpose_mul_mul, quadratic_form_single_one]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← real_quadratic_form_transpose_mul_mul] at k
  exact k

end finite_place_sum.K.DifferentialGeneratingSystem

end
