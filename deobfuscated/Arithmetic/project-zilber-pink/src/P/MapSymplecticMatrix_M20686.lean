import P.ExistsBallEventuallyRegular_M33608
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.compatible_transform_monoid
open Matrix is_admissible_matrix SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def integer_matrix_bound_1 {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem cast_matrix_mul [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem map_int_smul_rat (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem cast_matrix_neg_1 (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem map_int_cast_sub (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem map_int_cast_transpose (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem integer_matrix_bound_mono {K K' : ℤ} {M : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) (hK : K ≤ K') : integer_matrix_bound_1 K' M := fun i j => (h i j).trans hK
theorem integer_matrix_bound_neg {K : ℤ} {M : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) : integer_matrix_bound_1 K (-M) := fun i j => by simpa using h i j
theorem integer_matrix_bound_transpose {K : ℤ} {M : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) : integer_matrix_bound_1 K Mᵀ := fun i j => h j i
theorem matrix_bound_add {K K' : ℤ} {M M' : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) (h' : integer_matrix_bound_1 K' M') : integer_matrix_bound_1 (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_bound_sub {K K' : ℤ} {M M' : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) (h' : integer_matrix_bound_1 K' M') : integer_matrix_bound_1 (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem matrix_bound_smul {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : integer_matrix_bound_1 K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : integer_matrix_bound_1 (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem integer_matrix_bound_mul [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : integer_matrix_bound_1 K M) (h' : integer_matrix_bound_1 K' M') : integer_matrix_bound_1 (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem integer_matrix_bound_mul_1 [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : integer_matrix_bound_1 (Y ^ a) M) (h' : integer_matrix_bound_1 (Y ^ b) M') : integer_matrix_bound_1 (Y ^ (a + b + 1)) (M * M') :=
  integer_matrix_bound_mono (integer_matrix_bound_mul h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem integer_matrix_bound_pow_mono {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : integer_matrix_bound_1 (Y ^ a) M) (hab : a ≤ b) : integer_matrix_bound_1 (Y ^ b) M :=
  integer_matrix_bound_mono h (pow_le_pow_right₀ hY hab)
theorem integer_matrix_bound_add {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : integer_matrix_bound_1 (Y ^ a) M) (h' : integer_matrix_bound_1 (Y ^ a) M') :
    integer_matrix_bound_1 (Y ^ (a + 1)) (M + M') :=
  integer_matrix_bound_mono (matrix_bound_add h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem integer_matrix_bound_sub {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : integer_matrix_bound_1 (Y ^ a) M) (h' : integer_matrix_bound_1 (Y ^ a) M') :
    integer_matrix_bound_1 (Y ^ (a + 1)) (M - M') :=
  integer_matrix_bound_mono (matrix_bound_sub h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem integer_matrix_bound_smul {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : integer_matrix_bound_1 (Y ^ a) M) :
    integer_matrix_bound_1 (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact matrix_bound_smul t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def integral_period_block_matrix (c : ℤ) (a : upper_half_plane_relation g ℤ) (v : is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ) : upper_half_plane_relation (g + r) ℤ :=
  reindex (spe_100 g r) (spe_100 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def integral_tensor_pairing (p q : is_projective_tensor_power g r ℤ) : IteratedIdealBounds r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem map_symplectic_matrix_1 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem integer_matrix_bound_symplectic : integer_matrix_bound_1 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem map_block_expression_rat (c : ℤ) (a : upper_half_plane_relation g ℤ) (v : is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ) :
    (integral_period_block_matrix c a v S).map (Int.cast : ℤ → ℚ) = bounded_aeval_of_common_denominator (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  simp only [integral_period_block_matrix, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← map_symplectic_matrix_1, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem cast_bilinear_operation (p q : is_projective_tensor_power g r ℤ) : (integral_tensor_pairing p q).map (Int.cast : ℤ → ℚ) = bilinear_operation_bound (p.map Int.cast) (q.map Int.cast) := by
  simp only [integral_tensor_pairing, bilinear_operation_bound, map_int_cast_sub, cast_matrix_mul, map_int_cast_transpose, map_symplectic_matrix_1]
  rfl

section
variable {a b c d : Type}
theorem integer_matrix_bound_from_blocks {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : integer_matrix_bound_1 K A) (hB : integer_matrix_bound_1 K B) (hC : integer_matrix_bound_1 K C) (hD : integer_matrix_bound_1 K D) : integer_matrix_bound_1 K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem matrix_bound_from_cols_1 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : integer_matrix_bound_1 K A) (hB : integer_matrix_bound_1 K B) : integer_matrix_bound_1 K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem matrix_bound_from_rows {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : integer_matrix_bound_1 K A) (hB : integer_matrix_bound_1 K B) : integer_matrix_bound_1 K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem integer_matrix_bound_zero {K : ℤ} (hK : 0 ≤ K) : integer_matrix_bound_1 K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem integer_matrix_bound_diagonal [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : integer_matrix_bound_1 K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem matrix_bound_reindex {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : integer_matrix_bound_1 K M) :
    integer_matrix_bound_1 K (reindex e f M) := fun i j => h _ _
end

theorem integer_block_matrix_bound {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : upper_half_plane_relation g ℤ} {v : is_projective_tensor_power g r ℤ} {S : IteratedIdealBounds r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : integer_matrix_bound_1 (Y ^ k) a) (wed_100 : integer_matrix_bound_1 (Y ^ k) v) (hS : integer_matrix_bound_1 (Y ^ k) S) : integer_matrix_bound_1 (Y ^ (k + 1)) (integral_period_block_matrix c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have h_le_771 := integer_matrix_bound_mul (integer_matrix_bound_transpose wed_100) (integer_matrix_bound_symplectic (g := g))
  have h_le_1590 : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have h_le_7274 : (Fintype.card (power_series_order_ideal g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans h_le_1590
  exact matrix_bound_reindex _ _ (integer_matrix_bound_from_blocks (integer_matrix_bound_mono ha h_le_1590) (matrix_bound_from_cols_1 (integer_matrix_bound_zero h0) (integer_matrix_bound_mono wed_100 h_le_1590))
    (matrix_bound_from_rows (integer_matrix_bound_neg (integer_matrix_bound_mono h_le_771 h_le_7274)) (integer_matrix_bound_zero h0))
    (integer_matrix_bound_from_blocks (integer_matrix_bound_diagonal h0 hc') (integer_matrix_bound_mono hS h_le_1590) (integer_matrix_bound_zero h0) (integer_matrix_bound_diagonal h0 (hc.trans h_le_1590))))
end

theorem linear_map_span_bound {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ x y, f (x + y) = f x + f y)
    (aeval_smul_of_homogeneous_2 : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [log_height_add_le_of_finrank_le]; exact T.add_mem hx hy
  | smul t x _ hx => rw [aeval_smul_of_homogeneous_2]; exact T.smul_mem t hx

theorem mem_span_of_bounded_multiple {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (int_109 : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (h_mem_481 : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t int_109, B, hB, h_mem_481⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem bilinear_operation_smul_smul {g r : ℕ} (s s' : ℚ) (p p' : is_projective_tensor_power g r ℚ) : bilinear_operation_bound (s • p) (s' • p') = (s * s') • bilinear_operation_bound p p' := by
  simp only [bilinear_operation_bound, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem pairing_eq_zero_of_orthogonal {g r : ℕ} (p : is_projective_tensor_power g r ℚ) : bilinear_operation_bound p 0 = 0 := by simp [bilinear_operation_bound]

theorem place_specialization_zero_1 {g : ℕ} : PlaceSpecialization (0 : upper_half_plane_relation g ℚ) := by simp [PlaceSpecialization]

theorem power_le_dimension_bound (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow_2 C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_le_6454 : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ h_le_6454 hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem uniform_submodule_estimate (h1 : is_admissible_matrix.block_coordinate_linearity_and_recovery) (h2 : is_admissible_matrix.matrix_translation_half_bound) : is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.theta_intermediate_polynomial_condition := by
  intro g r
  have h_loc_13421 := (h1 g r).1 ℚ
  have uniform_intermediate_valuation_condition_1 := (h1 g r).2.2.2
  obtain ⟨-, h_arg_7285, h_arg_375⟩ := (h2 g r).1 ℚ
  have block_matrix_identity_1 : bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) 0 = 0 := by
    have := (h_loc_13421 0 0 1 0 0 0 0 0 0).1; simpa using this
  have smul_bounded_aeval : ∀ (t c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_loc_13421 0 c t 0 a 0 v 0 S).1; rw [block_matrix_identity_1, zero_add] at this; simpa using this
  have block_matrix_add : ∀ (c c' : ℚ) (a a' : upper_half_plane_relation g ℚ) (v v' : is_projective_tensor_power g r ℚ) (S S' : IteratedIdealBounds r ℚ), bounded_aeval_of_common_denominator c a v S + bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_loc_13421 c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 pair_indexed_matrix L 𝔮 hG
    obtain ⟨tan_101, h_loc_10654, -, h_ne_zero_1096, h_loc_5334, h_loc_1905, h_mem_803, h_mem_1809, weight_le, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have lie_103 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have finite_group_eq : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_1528 : 0 ≤ Y := by positivity
    have h_le_6454 : 1 ≤ Y := by nlinarith
    have h_le_5311 : 2 ≤ Y := by nlinarith
    have h_loc_9699 : (N : ℤ) ≤ Y := by nlinarith
    have h_le_6392 : (q : ℤ) ≤ N := by exact_mod_cast h_loc_10654
    have h_ne_zero_449 : (0 : ℤ) < q := by exact_mod_cast tan_101
    have h_loc_7281 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_loc_2516 : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (power_series_order_ideal g) : ℤ) ≤ Y := by
      simp only [power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have blo_104 : integer_matrix_bound_1 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact integer_matrix_bound_symplectic
    have h_loc_13414 : integer_matrix_bound_1 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (h_ne_zero_1096 i j).trans h_loc_9699
    have h_loc_11650 : integer_matrix_bound_1 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_loc_5334 i j).trans h_loc_9699
    have h_loc_1783 : (q : ℚ) ≠ 0 := by exact_mod_cast tan_101.ne'
    set b : is_projective_tensor_power g r ℚ := is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound q V₀ with hb
    set c : IteratedIdealBounds r ℚ := is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound q S₀ with hc
    have h_le_2148 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound, smul_smul, mul_inv_cancel₀ h_loc_1783, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3.projective_realization_bound, smul_smul, mul_inv_cancel₀ h_loc_1783, one_smul]
    obtain ⟨-, height_bound_prod, hconj⟩ := h_arg_375 1 (one_mem _) b c
    have h_loc_5862 : rel_index_bound_and_finite_cover 1 b c * rel_index_bound_and_finite_cover 1 (-b) (-c) = 1 := by
      rw [height_bound_prod]; simp [bilinear_operation_bound, h_arg_7285]
    have h_loc_20844 : rel_index_bound_and_finite_cover 1 (-b) (-c) * rel_index_bound_and_finite_cover 1 b c = 1 := by
      obtain ⟨-, h_loc_17436, -⟩ := h_arg_375 1 (one_mem _) (-b) (-c)
      rw [h_loc_17436]; simp [bilinear_operation_bound, h_arg_7285]
    have hinv : (rel_index_bound_and_finite_cover 1 b c)⁻¹ = rel_index_bound_and_finite_cover 1 (-b) (-c) := Matrix.inv_eq_right_inv h_loc_5862
    have hφ : ∀ (t : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), PlaceSpecialization a → rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator t a v S * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        bounded_aeval_of_common_denominator t a (v - a * b + t • b) (S + bilinear_operation_bound b v - (2 : ℚ)⁻¹ • bilinear_operation_bound b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, h_loc_5862, Matrix.mul_one]
      simp
    have h_loc_22301 := (uniform_intermediate_valuation_condition_1 true 𝔥 pair_indexed_matrix L h_loc_1905).1
    have h_loc_19619 : ∀ (t : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ), a ∈ 𝔥 → v ∈ pair_indexed_matrix → S ∈ L →
        rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator t a v S * (rel_index_bound_and_finite_cover 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha wed_100 hS
      exact (h_mem_803 _).1 ((h_loc_22301 _).2 ⟨t, by simp, a, ha, v, wed_100, S, hS, rfl⟩)
    have noe_100 : ∀ {k : ℕ} (M : upper_half_plane_relation (g + r) ℤ), k ≤ 8 → integer_matrix_bound_1 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (power_le_dimension_bound g r N hk)
    have h_loc_168 : ∀ P Q : upper_half_plane_relation (g + r) ℚ, rel_index_bound_and_finite_cover 1 b c * (P + Q) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        rel_index_bound_and_finite_cover 1 b c * P * (rel_index_bound_and_finite_cover 1 b c)⁻¹ + rel_index_bound_and_finite_cover 1 b c * Q * (rel_index_bound_and_finite_cover 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : upper_half_plane_relation (g + r) ℚ), rel_index_bound_and_finite_cover 1 b c * (t • P) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ =
        t • (rel_index_bound_and_finite_cover 1 b c * P * (rel_index_bound_and_finite_cover 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conj_zero : rel_index_bound_and_finite_cover 1 b c * (0 : upper_half_plane_relation (g + r) ℚ) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_loc_12507 : rel_index_bound_and_finite_cover 1 b c * (rel_index_bound_and_finite_cover 1 (-b) (-c) * A * rel_index_bound_and_finite_cover 1 b c) * (rel_index_bound_and_finite_cover 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_5862, Matrix.one_mul, Matrix.mul_assoc, h_loc_5862, Matrix.mul_one]
    have h_le_8709 : rel_index_bound_and_finite_cover 1 (-b) (-c) * A * rel_index_bound_and_finite_cover 1 b c ∈ mk true 𝔥 pair_indexed_matrix L := (h_mem_803 _).2 (by rw [h_loc_12507]; exact hA)
    obtain ⟨t, -, a, ha, v, wed_100, S, hS, hXe⟩ := (h_loc_22301 _).1 h_le_8709
    have h_mem_1416 : bounded_aeval_of_common_denominator t a v S = t • bounded_aeval_of_common_denominator 1 0 0 0 + bounded_aeval_of_common_denominator 0 a 0 0 + bounded_aeval_of_common_denominator 0 0 v 0 + bounded_aeval_of_common_denominator 0 0 0 S := by
      rw [smul_bounded_aeval, block_matrix_add, block_matrix_add, block_matrix_add]; simp
    rw [← h_loc_12507, hXe, h_mem_1416, h_loc_168, h_loc_168, h_loc_168, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine mem_span_of_bounded_multiple (q : ℚ) h_loc_1783 (h_loc_19619 1 0 0 0 𝔥.zero_mem pair_indexed_matrix.zero_mem L.zero_mem) (integral_period_block_matrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_le_950 : integer_matrix_bound_1 (Y ^ 2) ((2 : ℤ) • S₀) := integer_matrix_bound_smul h_mem_1528 2 (by rw [pow_one]; norm_num; linarith) h_loc_11650
        refine noe_100 _ (show 3 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 ?_ (integer_matrix_bound_zero (pow_nonneg h_mem_1528 2)) (integer_matrix_bound_pow_mono h_le_6454 h_loc_13414 (by norm_num)) h_le_950)
        rw [abs_of_pos h_ne_zero_449]; nlinarith
      · rw [map_block_expression_rat, hφ 1 0 0 0 place_specialization_zero_1, smul_bounded_aeval, h_le_2148, map_int_smul_rat, hSc]
        congr 1 <;> simp [bilinear_operation_bound] <;> module
    ·
      refine linear_map_span_bound _ (fun a => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 a 0 0 * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_mem_1809 ha)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_loc_21507 : integer_matrix_bound_1 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple (2 * (q : ℚ) ^ 2) (by positivity) (h_loc_19619 0 _ 0 0 ha₀ pair_indexed_matrix.zero_mem L.zero_mem)
        (integral_period_block_matrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-integral_tensor_pairing V₀ (A₀ * V₀))) ?_ ?_
      · have h_loc_752 : integer_matrix_bound_1 (Y ^ 3) (A₀ * V₀) := integer_matrix_bound_mul_1 h_mem_1528 hcard h_loc_21507 h_loc_13414
        have h_loc_21736 : integer_matrix_bound_1 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_loc_21507 : integer_matrix_bound_1 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : integer_matrix_bound_1 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := integer_matrix_bound_neg (integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) h_loc_752 : integer_matrix_bound_1 (Y ^ (1 + 3)) _) (by norm_num))
        have h_loc_24959 : integer_matrix_bound_1 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_752) blo_104) h_loc_13414
        have h_loc_3832 : integer_matrix_bound_1 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_13414) blo_104) h_loc_752
        have h_loc_24669 : integer_matrix_bound_1 (Y ^ 7) (-integral_tensor_pairing V₀ (A₀ * V₀)) := integer_matrix_bound_neg (integer_matrix_bound_sub h_le_5311 h_loc_24959 h_loc_3832)
        exact noe_100 _ (show 8 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by simp; positivity) h_loc_21736 h2' h_loc_24669)
      · rw [map_block_expression_rat, hφ 0 _ 0 0 (h_loc_1905.1 _ ha₀), smul_bounded_aeval, map_int_smul_rat, cast_matrix_neg_1, map_int_smul_rat, cast_matrix_mul, cast_matrix_neg_1,
          cast_bilinear_operation, cast_matrix_mul, h_le_2148]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [bilinear_operation_smul_smul, pairing_eq_zero_of_orthogonal]; push_cast; module
    ·
      refine linear_map_span_bound _ (fun v => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 0 v 0 * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (weight_le wed_100)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_loc_9899 : integer_matrix_bound_1 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple (q : ℚ) h_loc_1783 (h_loc_19619 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (integral_period_block_matrix 0 0 ((q : ℤ) • V₁) (integral_tensor_pairing V₀ V₁)) ?_ ?_
      · have h_loc_21736 : integer_matrix_bound_1 (Y ^ 5) ((q : ℤ) • V₁) := integer_matrix_bound_pow_mono h_le_6454 (integer_matrix_bound_smul h_mem_1528 _ (by
          rw [pow_one, abs_of_pos h_ne_zero_449]; linarith) h_loc_9899 : integer_matrix_bound_1 (Y ^ (1 + 1)) _) (by norm_num)
        have h_loc_24959 : integer_matrix_bound_1 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_9899) blo_104) h_loc_13414
        have h_loc_3832 : integer_matrix_bound_1 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_transpose h_loc_13414) blo_104) h_loc_9899
        exact noe_100 _ (show 6 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by simp; positivity) (integer_matrix_bound_zero (pow_nonneg h_mem_1528 5)) h_loc_21736
          (integer_matrix_bound_sub h_le_5311 h_loc_24959 h_loc_3832))
      · rw [map_block_expression_rat, hφ 0 0 _ 0 place_specialization_zero_1, smul_bounded_aeval, map_int_smul_rat, cast_bilinear_operation, h_le_2148]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), bilinear_operation_smul_smul]; simp [bilinear_operation_bound]
    ·
      refine linear_map_span_bound _ (fun S => rel_index_bound_and_finite_cover 1 b c * bounded_aeval_of_common_denominator 0 0 0 S * (rel_index_bound_and_finite_cover 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [block_matrix_identity_1]; exact conj_zero
      · intro x y; beta_reduce; rw [← h_loc_168, block_matrix_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, smul_bounded_aeval]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have h_loc_22386 : integer_matrix_bound_1 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple 1 one_ne_zero (h_loc_19619 0 0 0 _ 𝔥.zero_mem pair_indexed_matrix.zero_mem hS₁) (integral_period_block_matrix 0 0 0 S₂) ?_ ?_
      · exact noe_100 _ (show 2 ≤ 8 by norm_num) (integer_block_matrix_bound h_mem_1528 h_loc_2516 (by rw [abs_zero]; exact pow_nonneg h_mem_1528 _) (integer_matrix_bound_zero (pow_nonneg h_mem_1528 1))
          (integer_matrix_bound_zero (pow_nonneg h_mem_1528 1)) h_loc_22386)
      · rw [map_block_expression_rat, hφ 0 0 0 _ place_specialization_zero_1, one_smul]; simp [bilinear_operation_bound]
  ·
    intro N γ 𝔮 h_arg_4013 hγ h_loc_4694 h_mem_803 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have lie_103 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have finite_group_eq : (2 : ℤ) ≤ C := by simp [hC]; omega
    have h_mem_1528 : 0 ≤ Y := by positivity
    have h_loc_9699 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (power_series_order_ideal (g + r)) : ℤ) ≤ Y := by
      simp only [power_series_order_ideal, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_loc_19645 : integer_matrix_bound_1 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_loc_9699
    have h_loc_20543 : integer_matrix_bound_1 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_loc_4694 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_loc_9699
    have int_109 : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_loc_7205 : exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = 1 := by
      rw [show exists_derivation_over_algebraic_extension γ⁻¹.1 * exists_derivation_over_algebraic_extension γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (cast_matrix_mul _ _).symm, int_109]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h_loc_3294 : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
      rw [show exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (cast_matrix_mul _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension γ⁻¹.1 := Matrix.inv_eq_left_inv h_loc_7205
    intro A hA
    have hA' : exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∈ h_arg_4013.toSubmodule := (h_mem_803 A).1 hA
    have hlo_120 : exists_derivation_over_algebraic_extension γ⁻¹.1 * (exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹) * exists_derivation_over_algebraic_extension γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_7205, Matrix.one_mul, Matrix.mul_assoc, h_loc_7205, Matrix.mul_one]
    rw [← hlo_120]
    refine linear_map_span_bound _ (fun X => exists_derivation_over_algebraic_extension γ⁻¹.1 * X * exists_derivation_over_algebraic_extension γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have scale_eq : integer_matrix_bound_1 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_loc_9699
      refine mem_span_of_bounded_multiple 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_mem_803 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_loc_3294, Matrix.one_mul, Matrix.mul_assoc, h_loc_3294, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := integer_matrix_bound_mul_1 h_mem_1528 hcard (integer_matrix_bound_mul_1 h_mem_1528 hcard h_loc_20543 scale_eq) h_loc_19645 i j
        exact hb.trans (power_le_dimension_bound g r N (by norm_num))
      · rw [one_smul, cast_matrix_mul, cast_matrix_mul]; rfl
end is_admissible_matrix.compatible_transform_monoid
