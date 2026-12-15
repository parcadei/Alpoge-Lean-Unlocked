import P.NormKroneckerEqMul_M15545
import P.WeightedIrreducibilityBounds_M28334

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares)
variable {g r : ℕ}

def block_diagonal_adjoint {R : Type} (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (j k : Fin r) : upper_half_plane_relation g R := of fun i i' => P (i, j) (i', k)
lemma left_block_mul_apply {R : Type} [CommRing R] (A : upper_half_plane_relation g R) (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (p q : power_series_order_ideal g × Fin r) :
    (norm_sq_mul_pow_le_sum_of_squares (Fin r) A * P) p q = (A * block_diagonal_adjoint P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, block_diagonal_adjoint, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma right_block_mul_apply {R : Type} [CommRing R] (A : upper_half_plane_relation g R) (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (p q : power_series_order_ideal g × Fin r) :
    (P * norm_sq_mul_pow_le_sum_of_squares (Fin r) A) p q = (block_diagonal_adjoint P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, block_diagonal_adjoint, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma matrix_eq_of_all_reductions_eq {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem matrix_power_complexity_eq (exists_independent_descent : elimination_zilber_pink_height_bound) : PointedDifferentialAlgebra.relative_derivation_of_matrix_difference := by
  intro g r σ τ τ' u D P mk ⟨padic_field_derivation, p1, p2, projection_eq_of_bracket_eq_zero⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := exists_independent_descent g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N is_compatible_lie_extension =>
    mul_eq_one_comm.1 (by rw [← map_mul, congruent_iff_map_zmod_eq.1 (hu N is_compatible_lie_extension), map_one])
  have : ∀ j k, ∃ B : upper_half_plane_relation g ℤ, complex_of_rooted_direction_system τ' * toR (exists_derivation_over_algebraic_extension B) = toR (exists_derivation_over_algebraic_extension B) * complex_of_rooted_direction_system τ' ∧
      ∀ N : ℕ, 0 < N → congruent_at_prime N (u N * block_diagonal_adjoint P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (exists_derivation_over_algebraic_extension (block_diagonal_adjoint P j k)) (by
      ext i i'
      have := congrFun (congrFun projection_eq_of_bracket_eq_zero (i, j)) (i', k)
      rw [left_block_mul_apply, right_block_mul_apply] at this
      exact this)
    have complex_auxiliary_function_1 : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • block_diagonal_adjoint P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (rational_matrix_int_smul (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (congruent_iff_eq_add_smul (N := e) (A := B) (B := 0)).1 (by
      have z : congruent_at_prime e ((e : ℤ) • block_diagonal_adjoint P j k) 0 := congruent_iff_eq_add_smul.2 ⟨_, (zero_add _).symm⟩
      rw [congruent_iff_map_zmod_eq, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← congruent_iff_map_zmod_eq.1 (hc e e0), map_mul, congruent_iff_map_zmod_eq.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [rational_matrix_int_smul, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ complex_auxiliary_function_1 hB], fun N is_compatible_lie_extension => ?_⟩
    have h1 : congruent_at_prime N (u (e * N) * block_diagonal_adjoint P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 is_compatible_lie_extension) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [congruent_iff_map_zmod_eq, map_mul, map_mul] at h1 ⊢
    rwa [congruent_iff_map_zmod_eq.1 (mk.cyclotomic_exponents_compatible N _ (Nat.mul_pos e0 is_compatible_lie_extension) (Dvd.intro_left e rfl))]
  choose B evr_100 blm_100 using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, ∀ j k, block_diagonal_adjoint P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have exists_monic_division_degree_bound : ∀ N : ℕ, 0 < N → weighted_degree_sequence_condition.Isr_100 N (norm_sq_mul_pow_le_sum_of_squares (Fin r) (u N) * P - P' * norm_sq_mul_pow_le_sum_of_squares (Fin r) (u N)) := fun N is_compatible_lie_extension p q => by
    rw [Matrix.sub_apply, left_block_mul_apply, right_block_mul_apply, hP]; exact blm_100 _ _ N is_compatible_lie_extension _ _
  have bounded_rename_monomial_mul_var : ∀ (N : ℕ) (A : upper_half_plane_relation g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (norm_sq_mul_pow_le_sum_of_squares (Fin r) A) =
      norm_sq_mul_pow_le_sum_of_squares (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) := fun N is_compatible_lie_extension => by
    obtain ⟨k, -, hk⟩ := mk.mul N is_compatible_lie_extension
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (norm_sq_mul_pow_le_sum_of_squares (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (norm_sq_mul_pow_le_sum_of_squares (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [bounded_rename_monomial_mul_var, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul]
      simp only [inv N is_compatible_lie_extension]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (exists_monic_division_degree_bound N is_compatible_lie_extension p q)
    · rw [congruent_iff_map_zmod_eq, map_mul, map_mul, map_zsmul] at hk
      rw [bounded_rename_monomial_mul_var, bounded_rename_monomial_mul_var, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨padic_field_derivation, matrix_eq_of_all_reductions_eq fun N is_compatible_lie_extension => ?_, matrix_eq_of_all_reductions_eq fun N is_compatible_lie_extension => ?_, ?_⟩, exists_monic_division_degree_bound⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N is_compatible_lie_extension
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N is_compatible_lie_extension
    have t : ∀ X : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (evr_100 p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [left_block_mul_apply, right_block_mul_apply]; exact this

theorem matrix_submodule_condition_6 : PointedDifferentialAlgebra.matrix_submodule_hypothesis_1 := fun E => matrix_power_complexity_eq E.fr.differential_field_condition_13

end is_admissible_matrix.ArithmeticMatrixTheory
