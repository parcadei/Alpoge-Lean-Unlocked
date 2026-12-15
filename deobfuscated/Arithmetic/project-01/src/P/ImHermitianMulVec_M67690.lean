import P.OfRealMatrixMul_M40100
import P.ResidueMatrixBound_M69575
import P.BranchedFiberData_M63081
import P.TangentMinorCrossIdentity_M68913

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2

open ComplexArithmetic.K Matrix
open scoped ComplexOrder

private theorem im_hermitian_mul_vec {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (DualLieFrames.T.weighted_product_bound H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [DualLieFrames.T.weighted_product_bound, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem exists_period_matrices {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DualLieFrames.T.PeriodPairCorrespondence Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (DualLieFrames.T.weighted_product_bound H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), Adj_101 Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ eve_101 Ω a ∈ Λ → ∃ l, a = exists_kernel_vector_or_bounded_multiplier l) ∧ (∀ l, N *ᵥ eve_101 Ω (k • exists_kernel_vector_or_bounded_multiplier l) ∈ Λ) ∧
      ∀ a b, (DualLieFrames.T.weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := exists_lattice_matrix_basis Λ hΛ.2
  have basis (a : polynomial_map_family_condition g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : polynomial_map_family_condition g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ := of D
  have hE (x y : polynomial_map_family_condition g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (DualLieFrames.T.weighted_product_bound H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [im_hermitian_mul_vec] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [im_hermitian_mul_vec, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [DualLieFrames.T.SmoothMorphisms.hermitian_pairing_swap_2 pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have h_loc_13677 (x : polynomial_map_family_condition g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have h_le_5530 (x y : polynomial_map_family_condition g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (DualLieFrames.T.weighted_product_bound H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, h_loc_13677]
    simp [DualLieFrames.T.weighted_product_bound, mulVec_smul, dotProduct_smul]
  have twisted_real_part_cosine_bound (z y : Fin g → ℂ) : (DualLieFrames.T.weighted_product_bound H y z).re = (DualLieFrames.T.weighted_product_bound H z y).re := by
    rw [DualLieFrames.T.SmoothMorphisms.hermitian_pairing_swap_2 pos.1, Complex.conj_re]
  have pos_def_mul_one_sub_ad : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := h_le_5530 (Pi.single b 1) (Pi.single a 1)
      rw [twisted_real_part_cosine_bound, ← h_le_5530] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, h_le_5530]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, hC⟩ := exists_nonsingular_period_approximation hj alt pos_def_mul_one_sub_ad
  have det := pos_def_mul_one_sub_ad.det_pos.ne'
  have cast (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_loc_21107 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  let T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ eve_101 Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, eve_101]
    congr 3 <;> exact funext fun i => by simp [T, complex_of_rooted_direction_system, mulVec, dotProduct]
  have h_loc_3002 (m : polynomial_map_family_condition g → ℤ) : T (fun i => m i) = exists_kernel_vector_or_bounded_multiplier ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, exists_kernel_vector_or_bounded_multiplier, mulVec, dotProduct]
  have modular_map_injective_of_pos : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ eve_101 Ω a := by rw [← hper]; rfl
  have h_loc_13008 (m : polynomial_map_family_condition g → ℤ) : N *ᵥ eve_101 Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_loc_21107)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, h_mem_2487, hN, Int.natAbs_ne_zero.2 h_loc_21107, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (h_loc_3002 m)⟩
    rw [hper]
    exact modular_map_injective_of_pos (by rw [hm, hT]; simp)
  · have h := h_loc_13008 (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [h_loc_3002, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show exists_kernel_vector_or_bounded_multiplier _ = C.det • exists_kernel_vector_or_bounded_multiplier l by ext <;> simp [exists_kernel_vector_or_bounded_multiplier], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity a
    obtain ⟨y, rfl⟩ := exists_theta_mem_mul_with_smul_identity b
    rw [hT, hT, hsym, hE]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_prime_ideal_condition_2
