import P.InvariantPairApproximation_M88224
import P.OfRealMatrixMul_M40100

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g q : ℕ} (F : Com_100 A e g)

private theorem FlatGradedFrame.flat_frame_mul_cancel {P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ} {j B C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ} (h : FlatGradedFrame P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem complex_cast_matrix_mul_1 (B C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem real_cast_int_matrix_mul (B C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem map_int_real_complex (C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem ramification_form_expansion (C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [real_cast_int_matrix_mul, real_cast_int_matrix_mul, transpose_map]

private theorem period_matrix_mul_vec_injective {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ}
    (hP : N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.flat_graded_frame.2.1 (by
  have cast (x : polynomial_map_family_condition g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_form_of_period_factorization {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ}
    (hP : N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsForm_1 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (polynomial_map_family_condition g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (period_matrix_mul_vec_injective F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, eve_101]
    congr 3 <;> exact funext fun i => by simp [hT, complex_of_rooted_direction_system, mulVec, dotProduct]
  · ext <;> simp [hT, exists_kernel_vector_or_bounded_multiplier, mulVec, dotProduct]
  · rw [ramification_form_expansion, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem lattice_embedding_eq_period_mul_vec (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) = period_matrix_1 Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, eve_101]
  congr 2

theorem Com_100.exists_polarization_form {Γ} (X : SeparatingFormFamily g q (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ eve_101 X.Ω a)) :
    ∃ T E, F.IsForm_1 X.Ω N T E ∧ IsPolarizationOfExponent F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨j, hj, linear_polynomial_independence_bound⟩ := exists_flat_frame_of_orbit_approximation X.exi_130
  have first (u : polynomial_map_family_condition g) : ∃ c : polynomial_map_family_condition g → ℤ, N *ᵥ (period_matrix_1 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ eve_101 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, lattice_embedding_eq_period_mul_vec X.Ω l ▸ e⟩
  have second (u : polynomial_map_family_condition g) : ∃ d : polynomial_map_family_condition g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * period_matrix_1 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : polynomial_map_family_condition g → ℤ) ∘ Sum.inl, (Pi.single u 1 : polynomial_map_family_condition g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, lattice_embedding_eq_period_mul_vec, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * period_matrix_1 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, N * (period_matrix_1 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * period_matrix_1 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ} (h : N * (period_matrix_1 X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (period_matrix_1 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.flat_frame_mul_cancel (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have lie_filtration_condition : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, real_cast_int_matrix_mul, complex_cast_matrix_mul_1, map_int_real_complex, map_int_real_complex, ← Matrix.mul_assoc (period_matrix_1 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have bounded_automorphy_condition : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.flat_graded_frame.flat_frame_mul_cancel (by
    dsimp only
    rw [scalar, real_cast_int_matrix_mul, complex_cast_matrix_mul_1, map_int_real_complex, map_int_real_complex, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [complex_cast_matrix_mul_1, complex_cast_matrix_mul_1, map_int_real_complex, ← Matrix.mul_assoc (period_matrix_1 _), ← Matrix.mul_assoc, hC,
      F.flat_graded_frame.1, ← Matrix.mul_assoc (period_matrix_1 _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := exists_form_of_period_factorization F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, linear_polynomial_independence_bound.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := linear_polynomial_independence_bound.positive.conjTranspose_mul_mul_same (period_matrix_mul_vec_injective F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← ramification_form_expansion] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, lie_filtration_condition, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, bounded_automorphy_condition,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem Com_100.exists_positive_form_presentation {E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, Adj_101 Ω ∧ N.det ≠ 0 ∧ F.IsForm_1 Ω N T E := by
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, rfl⟩ := exists_nonsingular_period_approximation F.flat_graded_frame alt pos
  obtain ⟨T, hT⟩ := exists_form_of_period_factorization F hP
  exact ⟨Ω, N, T, h_mem_2487, hN, hT⟩

end NumberFieldEmbeddings_1
