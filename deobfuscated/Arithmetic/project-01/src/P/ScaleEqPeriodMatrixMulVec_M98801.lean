import P.CompatibleSelfAdjointProjection_M42869
import P.ExistsAlgebraicallyClosedLift_M91419

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem complex_cast_mul_vec {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
    X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

private theorem adjoint_orbit_block_identity (h_mem_2487 : Adj_101 Ω) (δ₀ : δ ≠ 0) {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {L : Matrix (Fin g) (Fin g) ℂ}
    (hF : F.map ((↑) : ℤ → ℝ) = (δ : ℝ) • E) (block_sum_equiv : E * E = E)
    (lin : period_matrix_1 Ω * E.map ((↑) : ℝ → ℂ) = L * period_matrix_1 Ω) :
    ∃ c ≤ g, ∃ (W : Matrix (Fin c) (Fin c) ℂ) (A : Matrix (Fin g) (Fin c) ℂ)
      (U : Matrix (Fin g ⊕ Fin g) (Fin c ⊕ Fin c) ℝ) (S : Matrix (Fin c ⊕ Fin c) (Fin g ⊕ Fin g) ℝ), Adj_101 W ∧
      period_matrix_1 Ω * U.map ((↑) : ℝ → ℂ) = A * period_matrix_1 W ∧ Uᵀ * -J (Fin g) ℝ * U = -J (Fin c) ℝ ∧
      (∀ x (m : _ → ℤ), U *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m') ∧ E * U = U ∧ U * S = E := by
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, US, hypersurface_size_condition_2, int⟩ := period_matrix_of_scaled_idempotent Complex.ofRealHom h_mem_2487
    (Int.natCast_ne_zero.2 δ₀) (e := F) (N := L)
    (Matrix.map_injective (Int.cast_injective (α := ℝ)) (by
      have e : ((δ : ℤ) • F).map ((↑) : ℤ → ℝ) = (δ : ℝ) • F.map (↑) := by
        ext
        simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      beta_reduce
      rw [map_int_cast_mul_2, e, hF, Matrix.smul_mul, Matrix.mul_smul, block_sum_equiv]))
    (by
      rw [← lin, ← Matrix.mul_smul, ← map_int_cast_real_complex, hF]
      congr 1
      ext; simp)
  replace US : U * S = E := smul_right_injective _ (Nat.cast_ne_zero.2 δ₀ : (δ : ℝ) ≠ 0) (by
    simpa using US.trans hF)
  exact ⟨c, hc, W, A, U, S, hW, hA, form, int, by rw [← US, Matrix.mul_assoc, hypersurface_size_condition_2, Matrix.mul_one], US⟩

private theorem scale_eq_period_matrix_mul_vec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
    eve_101 W a = period_matrix_1 W *ᵥ fun i => (Sum.elim a.1 a.2 i : ℝ) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem exists_symmetric_index_preserving_min {n : ℕ} (a b : V (Fin n)) :
    sym a b = Sum.elim a.1 a.2 ⬝ᵥ -J (Fin n) ℝ *ᵥ Sum.elim b.1 b.2 := by
  simp [sym, J, fromBlocks_neg, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec]

theorem CompatibleSelfAdjointProjection.exists_period_map (h_mem_2487 : Adj_101 Ω) (h : CompatibleSelfAdjointProjection Ω e) (δ₀ : δ ≠ 0)
    (exists_bounded_rational_representation : ∀ l, ∃ l', δ • e (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l') : ∃ c ≤ g, ∃ (Ω' : Matrix (Fin c) (Fin c) ℂ)
      (T : V (Fin c) →ₗ[ℝ] V (Fin g)), PeriodMapCompatibility Ω Ω' T ∧ LinearMap.range T = LinearMap.range e := by
  let s (n : ℕ) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
  have elim {n} (x) : Sum.elim (s n x).1 (s n x).2 = x := Sum.elim_comp_inl_inr x
  have h_loc_22899 {n} (W) (x) : eve_101 W (s n x) = period_matrix_1 W *ᵥ fun i => (x i : ℝ) := by rw [scale_eq_period_matrix_mul_vec, elim]
  have h_loc_22887 {n} (x y) : sym (s n x) (s n y) = x ⬝ᵥ -J (Fin n) ℝ *ᵥ y := by rw [exists_symmetric_index_preserving_min, elim, elim]
  have h_loc_23389 {n} (m : Fin n ⊕ Fin n → ℤ) : s n ((↑) ∘ m) = exists_kernel_vector_or_bounded_multiplier (m ∘ .inl, m ∘ .inr) := rfl
  have h_loc_4621 {n} (l) : exists_kernel_vector_or_bounded_multiplier l = s n ((↑) ∘ Sum.elim l.1 l.2) := rfl
  let E := LinearMap.toMatrix' ((s g).symm.toLinearMap ∘ₗ e ∘ₗ (s g).toLinearMap)
  have hE (x) : e (s g x) = s g (E *ᵥ x) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact ((s g).apply_symm_apply _).symm
  choose f hf using fun i : Fin g ⊕ Fin g => exists_bounded_rational_representation (Pi.single i 1 ∘ .inl, Pi.single i 1 ∘ .inr)
  obtain ⟨L, hL⟩ := h.linear
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, int, weighted_degree, US⟩ := adjoint_orbit_block_identity h_mem_2487 δ₀ (E := E) (L := L)
    (F := of fun k i => Sum.elim (f i).1 (f i).2 k)
    (by
      ext k i
      have := hf i
      rw [← h_loc_23389, hE, h_loc_4621, ← map_nsmul] at this
      simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun ((s g).injective this) k).symm)
    (ext_iff_mulVec.2 fun x => (s g).injective (by rw [← mulVec_mulVec, ← hE, ← hE, h.idempotent]))
    (by
      ext k i
      have := hL (s g (Pi.single i 1))
      rw [hE, h_loc_22899, h_loc_22899, ← complex_cast_mul_vec, mulVec_mulVec, mulVec_mulVec] at this
      simpa [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)] using congrFun this k)
  have hT (x) : ((s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap) (s c x) = s g (U *ᵥ x) := by simp
  generalize (s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap = T at hT
  refine ⟨c, hc, W, T, ⟨hW, ⟨A, (s c).surjective.forall.2 fun x => ?_⟩, (s c).surjective.forall₂.2 fun x y => ?_,
    (s c).surjective.forall.2 fun x l k => ?_⟩, le_antisymm ?_ ?_⟩
  · rw [hT, h_loc_22899, h_loc_22899, ← complex_cast_mul_vec, mulVec_mulVec, mulVec_mulVec, hA]
  · rw [hT, hT, h_loc_22887, h_loc_22887, ← vecMul_transpose U, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form]
  · rw [hT, h_loc_4621] at k
    obtain ⟨m, rfl⟩ := int x _ ((s g).injective k)
    exact ⟨_, h_loc_23389 m⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s c).surjective a
    exact ⟨s g (U *ᵥ x), by rw [hE, hT, mulVec_mulVec, weighted_degree]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s g).surjective a
    exact ⟨s c (S *ᵥ x), by rw [hE, hT, mulVec_mulVec, US]⟩

end NumberFieldEmbeddings_1
