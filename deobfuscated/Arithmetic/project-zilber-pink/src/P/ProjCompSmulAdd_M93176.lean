import P.WeightedIrreducibilityBounds_M28334

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]

theorem exists_skew_scaled_inverse {G : Matrix k k ℤ} (h : Gᵀ = -G) :
    ∃ K, K * G = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ G * K = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ Kᵀ = -K := by
  have t : (G * G.adjugate)ᵀ * G.adjugate = (G.det • 1)ᵀ * G.adjugate := by rw [mul_adjugate]
  rw [transpose_mul, h, mul_neg, neg_mul, mul_assoc, mul_adjugate, transpose_smul, transpose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at t
  exact ⟨G.det • G.adjugate, by rw [smul_mul_assoc, adjugate_mul, smul_smul, sq],
    by rw [mul_smul_comm, mul_adjugate, smul_smul, sq], neg_eq_iff_eq_neg.1 t⟩

theorem definite_matrix_restriction {E : Matrix ι ι ℤ} {j : Matrix ι ι ℝ} {C : Matrix ι k ℤ} {A : Matrix k k ℝ} (f : ℤ →+* ℝ)
    (hE : Eᵀ = -E) (blo_104 : jᵀ * E.map f = -(E.map f * j)) (hd : ∀ x, x ⬝ᵥ (E.map f * j) *ᵥ x = 0 → x = 0)
    (hC : ∀ a, C *ᵥ a = 0 → a = 0) (hA : j * C.map f = C.map f * A) : (Cᵀ * E * C).det ≠ 0 ∧ ∃ K : Matrix k ι ℤ,
      C * K * C = (Cᵀ * E * C).det ^ 2 • C ∧ (C * K)ᵀ * E = E * (C * K) ∧ j * (C * K).map f = (C * K).map f * j := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_skew_scaled_inverse (G := Cᵀ * E * C) (by simp [transpose_mul, hE, Matrix.mul_assoc])
  have exists_congruent_lift_of_small_coordinates : (Cᵀ * E * C).map f = (C.map f)ᵀ * E.map f * C.map f :=
    (Matrix.map_mul (f := f)).trans (congrArg (· * C.map f) (Matrix.map_mul (f := f)))
  have hA' : (C.map f)ᵀ * jᵀ = Aᵀ * (C.map f)ᵀ := by rw [← transpose_mul, hA, transpose_mul]
  have g1 : (C.map f)ᵀ * (E.map f * j * C.map f) = (Cᵀ * E * C).map f * A := by
    rw [exists_congruent_lift_of_small_coordinates]
    simp only [Matrix.mul_assoc, hA]
  have ga : (Cᵀ * E * C).map f * A = -(Aᵀ * (Cᵀ * E * C).map f) := by
    rw [← g1, exists_congruent_lift_of_small_coordinates, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, ← hA', Matrix.mul_assoc _ jᵀ, blo_104]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, _root_.neg_neg]
  have d0 : (Cᵀ * E * C).det ≠ 0 := fun h => by
    obtain ⟨a, a0, ha⟩ := exists_mulVec_eq_zero_iff.2 h
    refine a0 (hC a (funext fun i => f.injective_int (((f.map_mulVec C a i).trans (congrFun (hd _ ?_) i)).trans
      (map_zero f).symm)))
    rw [mulVec_mulVec, ← vecMul_transpose (C.map f), ← dotProduct_mulVec, mulVec_mulVec, g1, ga, neg_mulVec,
      ← mulVec_mulVec, show (Cᵀ * E * C).map f *ᵥ (f ∘ a) = 0 from funext fun i =>
        (f.map_mulVec _ a i).symm.trans ((congrArg f (congrFun ha i)).trans (map_zero f)), mulVec_zero, neg_zero,
      dotProduct_zero]
  refine ⟨d0, K * (Cᵀ * E), by rw [Matrix.mul_assoc, Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, Matrix.mul_smul, Matrix.mul_one],
    by simp [transpose_mul, hE, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Matrix.mul_assoc], ?_⟩
  replace shifted_commutator_sandwich_eq_zero := congrArg f.mapMatrix shifted_commutator_sandwich_eq_zero
  replace mul_106 := congrArg f.mapMatrix mul_106
  replace ga := congrArg (K.map f * · * K.map f) ga
  rw [map_mul, map_zsmul, map_one, f.mapMatrix_apply, f.mapMatrix_apply] at shifted_commutator_sandwich_eq_zero mul_106
  beta_reduce at ga
  rw [← mul_assoc, shifted_commutator_sandwich_eq_zero, mul_neg, neg_mul, mul_assoc (K.map f), mul_assoc Aᵀ, mul_106, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_smul_comm, mul_one, ← smul_neg] at ga
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc A,
    show A * K.map f = -(K.map f * Aᵀ) from smul_right_injective (k → k → ℝ) (pow_ne_zero 2 d0) ga, Matrix.neg_mul, Matrix.mul_assoc _ Aᵀ, ← Matrix.mul_assoc Aᵀ,
    transpose_map, ← hA', Matrix.mul_assoc _ jᵀ, blo_104]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, _root_.neg_neg]

theorem kronecker_identity_mul_vec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × k → R) (i j) :
    (norm_sq_mul_pow_le_sum_of_squares k A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem abs_mul_entry_le {a b : Type} {A : Matrix a ι ℤ} {B : Matrix ι b ℤ} {x y : ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ y) (i j) : |(A * B) i j| ≤ Fintype.card ι • (x * y) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))))

theorem proj_comp_smul_add (l1 : coefficientNorm_1) : modular_matrix_condition_3 := fun g r => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (power_series_order_ideal g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, fun τ hτ B Y hB blo_104 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, evr_100, blm_100, def_100⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := def_100.setFinite.fintype
  have norm_lt_one_of_trace_bounds : Fintype.card b ≤ n := def_100.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun l : b => (evr_100 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (power_series_order_ideal g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = valuation_nat_eq_one_of_comap_eq (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, hC, ← determinant_product_equations_of_fintype, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = valuation_nat_eq_one_of_comap_eq w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, blm_100]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg valuation_nat_eq_one_of_comap_eq h)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ y ∈ extend_matrix_subspace ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = valuation_nat_eq_one_of_comap_eq y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => curve_point_vanishing_of_fiber_hypotheses _ (blo_104 _ (evr_100 l.2).1)
  have e : (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := definite_matrix_restriction (E := norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) (j := norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← kronecker_identity_mul_vec_apply]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 def_100
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((kronecker_identity_mul_vec_apply (complex_of_rooted_direction_system τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, mul_apply, hC, ← determinant_product_equations_of_fintype, exists_positive_trace_ratio, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (abs_mul_entry_le (abs_mul_entry_le (A := Cᵀ) (B := norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (map_zeta_ratio_inv_action _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (map_zeta_ratio_inv_action _ _ _))
  generalize (Cᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * C).det = d at d0 shifted_commutator_sandwich_eq_zero dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at shifted_commutator_sandwich_eq_zero
  have padic_field_derivation := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨padic_field_derivation, by rw [← Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, Matrix.smul_mul], mul_106, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le norm_lt_one_of_trace_bounds).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) norm_lt_one_of_trace_bounds)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * MatrixSubmoduleGeometry.exists_positive_trace_ratio _ = MatrixSubmoduleGeometry.exists_positive_trace_ratio _ * _
    rwa [show MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [ThetaLevelHypotheses, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [shifted_commutator_sandwich_eq_zero]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ valuation_nat_eq_one_of_comap_eq w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ valuation_nat_eq_one_of_comap_eq w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 padic_field_derivation.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (evr_100 l.2).1

end is_admissible_matrix.PointedDifferentialAlgebra
