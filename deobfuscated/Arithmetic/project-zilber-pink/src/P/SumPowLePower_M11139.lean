import P.ProjectiveGeneratorsTrdegBound_M63989

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MatrixSubmodule_2
open Matrix is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors SiegelGeometry

theorem exists_common_positive_denominator_2 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : ι → ℤ, ∀ l, (N : ℚ) * t l = m l := by
  refine ⟨∏ l, (t l).den, Finset.prod_pos fun l _ => (t l).den_pos,
    fun l => (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)) * (t l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (t l).den) (Finset.mem_univ l)]
  have hb := Rat.mul_den_eq_num (t l)
  push_cast
  linear_combination (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℚ)) * hb

def fin_family_coordinate_degree_bound {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : ℕ := ∏ l' ∈ Finset.univ.erase l, D l'

theorem mul_prod_erase_1 {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : D l * fin_family_coordinate_degree_bound D l = ∏ l', D l' :=
  Finset.mul_prod_erase Finset.univ D (Finset.mem_univ l)

theorem mixed_radix_weight_le_pow {m X : ℕ} (D : Fin m → ℕ) (h : ∀ l, D l ≤ X) (l : Fin m) : fin_family_coordinate_degree_bound D l ≤ (X + 2) ^ m := by
  calc fin_family_coordinate_degree_bound D l ≤ X ^ (Finset.univ.erase l).card := Finset.prod_le_pow_card _ _ _ fun l' _ => h l'
    _ ≤ (X + 2) ^ (Finset.univ.erase l).card := Nat.pow_le_pow_left (by omega) _
    _ ≤ (X + 2) ^ m := Nat.pow_le_pow_right (by omega) (Finset.card_erase_le.trans (by simp))

def coordinate_block_matrix {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : power_series_order_ideal g) :
    Matrix (power_series_order_ideal g) (Fin r) ℤ :=
  Matrix.of fun k j => ∑ p : Fin (m * r), if p.modNat = j then b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) * ψ p.divNat i k else 0

def block_weight_coefficient {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ)
    (w : Matrix (power_series_order_ideal g) (Fin r) R) (i : power_series_order_ideal g) : R :=
  ∑ p : Fin (m * r), ((b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) : ℤ) : R) * ∑ k, (ψ p.divNat i k : R) * w k p.modNat

theorem matrix_weighted_sum_formula {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ)
    (b : Fin (m * r) → ℤ) (w : Matrix (power_series_order_ideal g) (Fin r) R) (i : power_series_order_ideal g) :
    ∑ k, ∑ j, ((coordinate_block_matrix ψ D b i k j : ℤ) : R) * w k j = block_weight_coefficient ψ D b w i := by
  simp only [coordinate_block_matrix, block_weight_coefficient, Matrix.of_apply, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  calc ∑ k, ∑ j, ∑ p : Fin (m * r),
        ((if p.modNat = j then b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j
      = ∑ k, ∑ p : Fin (m * r), ∑ j,
        ((if p.modNat = j then b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ p : Fin (m * r), ((b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) : ℤ) : R) * ((ψ p.divNat i k : R) * w k p.modNat) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_eq_single p.modNat (fun j _ hj => by rw [if_neg (Ne.symm hj)]; simp) (by simp), if_pos rfl]
          push_cast; ring
    _ = _ := Finset.sum_comm

theorem weighted_matrix_add_left {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ)
    (b b' : Fin (m * r) → ℤ) (w : Matrix (power_series_order_ideal g) (Fin r) R) (i : power_series_order_ideal g) :
    block_weight_coefficient ψ D (b + b') w i = block_weight_coefficient ψ D b w i + block_weight_coefficient ψ D b' w i := by
  simp only [block_weight_coefficient, Pi.add_apply, add_mul, Int.cast_add, Finset.sum_add_distrib]

theorem matrix_smul_apply {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (c : ℤ)
    (b : Fin (m * r) → ℤ) (w : Matrix (power_series_order_ideal g) (Fin r) R) (i : power_series_order_ideal g) :
    block_weight_coefficient ψ D (c • b) w i = (c : R) * block_weight_coefficient ψ D b w i := by
  simp only [block_weight_coefficient, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem weighted_matrix_mul_right {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (a : upper_half_plane_relation g ℚ)
    (hc : ∀ l, a * exists_derivation_over_algebraic_extension (ψ l) = exists_derivation_over_algebraic_extension (ψ l) * a) (w : Matrix (power_series_order_ideal g) (Fin r) ℚ) (i : power_series_order_ideal g) :
    block_weight_coefficient ψ D b (a * w) i = ∑ i', a i i' * block_weight_coefficient ψ D b w i' := by
  have step : ∀ l (j : Fin r), ∑ k, (ψ l i k : ℚ) * (a * w) k j = ∑ i', a i i' * ∑ k, (ψ l i' k : ℚ) * w k j := by
    intro l j
    have := congrFun (congrFun (show exists_derivation_over_algebraic_extension (ψ l) * (a * w) = a * (exists_derivation_over_algebraic_extension (ψ l) * w) by
      rw [← Matrix.mul_assoc, ← hc l, Matrix.mul_assoc]) i) j
    simpa [Matrix.mul_apply, exists_derivation_over_algebraic_extension] using this
  simp only [block_weight_coefficient, step]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

theorem weighted_matrix_eq_product_mul {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (hD : ∀ l, 0 < D l)
    (b : Fin (m * r) → ℤ) (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (i : power_series_order_ideal g) :
    block_weight_coefficient ψ D b v i = ((∏ l, D l : ℕ) : ℝ) *
      ((of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ *ᵥ
        fun j => (b j : ℝ)) i := by
  simp only [block_weight_coefficient, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    toR, exists_derivation_over_algebraic_extension, Matrix.map_apply, Rat.cast_intCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h_loc_6066 : (D p.divNat : ℝ) ≠ 0 := by exact_mod_cast (hD _).ne'
  rw [← mul_prod_erase_1 D p.divNat]
  push_cast
  field_simp

theorem sum_div_mod_eq_double_sum {M : Type} [AddCommMonoid M] {m r : ℕ} (F : Fin m → Fin r → M) :
    ∑ p : Fin (m * r), F p.divNat p.modNat = ∑ l, ∑ j, F l j := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  rfl

theorem matrix_sum_change_of_basis {R : Type} [Field R] [CharZero R] {g r m : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ)
    (φ : Fin r → upper_half_plane_relation g ℚ) (t : Fin r → Fin m → ℚ) (h_loc_1601 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ))
    (N : ℕ) (n : Fin (m * r) → ℤ) (hn : ∀ p : Fin (m * r), (N : ℚ) * (t p.modNat p.divNat * D p.divNat) = n p)
    (w : Matrix (power_series_order_ideal g) (Fin r) R) (i : power_series_order_ideal g) :
    block_weight_coefficient ψ D n w i = (N : R) * ((∏ l, D l : ℕ) : R) * ∑ j, ∑ k, ((φ j i k : ℚ) : R) * w k j := by
  have hn' : ∀ p : Fin (m * r), ((n p : ℤ) : R) = (N : R) * ((t p.modNat p.divNat : ℚ) : R) * (D p.divNat : R) :=
    fun p => by
      have := congrArg (Rat.cast : ℚ → R) (hn p)
      push_cast at this
      rw [← this]; ring
  simp only [block_weight_coefficient, Int.cast_mul, hn', h_loc_1601, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine (sum_div_mod_eq_double_sum (fun l j => (N : R) * ((t j l : ℚ) : R) * (D l : R) * (((fin_family_coordinate_degree_bound D l : ℕ) : ℤ) : R) *
    ∑ k, (ψ l i k : R) * w k j)).trans ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_prod_erase_1 D l]
  push_cast
  ring

theorem abs_weighted_entry_le {g r m X : ℕ} (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : power_series_order_ideal g)
    (hb : ∀ p, |b p| ≤ X) (hψ : ∀ l i k, |ψ l i k| ≤ X) (hD : ∀ l, D l ≤ X) (k : power_series_order_ideal g) (j : Fin r) :
    |coordinate_block_matrix ψ D b i k j| ≤ ((m * r : ℕ) : ℤ) * ((X : ℤ) * ((X : ℤ) + 2) ^ m * X) := by
  simp only [coordinate_block_matrix, Matrix.of_apply]
  have hPe : ∀ l, ((fin_family_coordinate_degree_bound D l : ℕ) : ℤ) ≤ ((X : ℤ) + 2) ^ m := fun l => by exact_mod_cast mixed_radix_weight_le_pow D hD l
  calc |∑ p : Fin (m * r), (if p.modNat = j then b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) * ψ p.divNat i k else 0)|
      ≤ ∑ p : Fin (m * r), |(if p.modNat = j then b p * (fin_family_coordinate_degree_bound D p.divNat : ℤ) * ψ p.divNat i k else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin (m * r), (X : ℤ) * ((X : ℤ) + 2) ^ m * X := Finset.sum_le_sum fun p _ => by
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (fin_family_coordinate_degree_bound D p.divNat : ℤ) by positivity)]
          exact mul_le_mul (mul_le_mul (hb p) (hPe _) (by positivity) (by positivity)) (hψ _ _ _) (abs_nonneg _)
            (by positivity)
        · simp only [abs_zero]; positivity
    _ = _ := by simp

theorem sum_pow_le_power (R X M : ℕ) (hM : 1 ≤ M) : R * (X * (M * X)) + X + 1 + 2 ≤ (X + 2) ^ (R + 3 + 2) * M := by
  have h1 := exists_uniform_power_bound (R + 3) X
  have h2 : X * X ≤ (X + 2) ^ 2 := by nlinarith
  have h3 : X + 3 ≤ 3 * (X + 2) ^ 2 := by nlinarith
  have h_loc_9582 : M * (X * X) ≤ M * (X + 2) ^ 2 := Nat.mul_le_mul_left M h2
  have h7 : X * (M * X) ≤ (X + 2) ^ 2 * M := by nlinarith
  have h5 : R * (X * (M * X)) ≤ R * ((X + 2) ^ 2 * M) := Nat.mul_le_mul_left R h7
  have abv_100 : 3 * (X + 2) ^ 2 ≤ 3 * (X + 2) ^ 2 * M := Nat.le_mul_of_pos_right _ hM
  have h4 : R * (X * (M * X)) + X + 1 + 2 ≤ (R + 3) * (X + 2) ^ 2 * M := by nlinarith
  calc _ ≤ _ := h4
    _ ≤ (X + 2) ^ (R + 3) * (X + 2) ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl
    _ = _ := by rw [← pow_add]
