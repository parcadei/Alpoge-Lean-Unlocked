import P.ExistsBoundedAnnihilatingPolynomial_M61202
import P.TorusApproximationOfLinearMaps_M29564
import P.TaylorSubstitutionOfScaledCoordinates_M15167
import P.ComputableMatrixNormScale_M87177

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds Polynomial

open private FlatGradedFrame.frame_mul_injective FlatGradedFrame.projective_matrix_descent IsInvariantCoveringOn.graded_frame_lattice_transfer from P.TorusApproximationOfLinearMaps_M29564

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem FlatGradedFrame.exists_period_intertwiner {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ} (p : FlatGradedFrame P j)
    (p' : FlatGradedFrame P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ integral_intertwiners j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, of_real_matrix_mul, of_real_matrix_mul, of_real_matrix_mul,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.presentation_support_restriction (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← map_int_cast_real_complex, Matrix.mul_assoc, ← of_real_matrix_mul, ha, of_real_matrix_mul, ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem IsInvariantCoveringOn.weighted_gram_sum_pos_def (hE : IsInvariantCoveringOn j E) (hle_121 : IsInvariantCoveringOn j' E') {r : ℕ} {a : Fin r → Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ integral_intertwiners j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.adjoint_matrix_identity (ha i), Matrix.mul_assoc _ _ ((a i).map _),
      ← map_int_cast_mul_2]
    rfl
  rw [e]
  have map_aeval_eq_aeval_map_of_compatible (i) := hle_121.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ => map_aeval_eq_aeval_map_of_compatible i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (map_aeval_eq_aeval_map_of_compatible i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hle_121.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem IsInvariantCoveringOn.sum_transpose_aeval_mul (hE : IsInvariantCoveringOn j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r → Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.matrix_sum_identity]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

def factorial_square_matrix_bound (t : ℕ) : ℕ := t * t * (matrix_growth_bound_2 (t * t) * t.factorial * matrix_norm_scale (t * t)) ^ 2 + t

theorem computable_polynomial_matrix : Computable factorial_square_matrix_bound := by
  have := computable_matrix_norm_scale
  have : Computable matrix_growth_bound_2 := by
    unfold matrix_growth_bound_2
    fun_prop
  unfold factorial_square_matrix_bound
  fun_prop

theorem matrix_condition_of_factorial_bound : algebraic_size_condition := by
  obtain ⟨H, hH, scale_reduction_of_atlas⟩ := exists_decomposition_of_trace_bound
  have := computable_polynomial_matrix
  refine ⟨fun t => H (factorial_square_matrix_bound t) + t * t, by fun_prop, ?_⟩
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, h_loc_19311, hQ, hM⟩ p' span ⟨h_mem_2487, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := exists_flat_frame_of_orbit_approximation h_mem_2487
  obtain ⟨j'', p'', integral_realization⟩ := exists_flat_frame_of_orbit_approximation hW
  obtain rfl : j' = j'' := p'.presentation_support_restriction (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [h_loc_19311] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, legendre_parameter⟩ := FlatGradedFrame.projective_matrix_descent p' p (T := N⁻¹ * Q) fun m => mem_period_lattice_iff.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_le_5680⟩ := FlatGradedFrame.projective_matrix_descent p p' (T := M * (t.factorial • N)) fun m => mem_period_lattice_iff.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (mem_period_lattice_iff.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.exi_117 integral_realization (IsInvariantCoveringOn.graded_frame_lattice_transfer integral_realization card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') legendre_parameter h_le_5680 (FlatGradedFrame.frame_mul_injective p (by
      have c : (t.factorial • (1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)).map ((↑) : ℤ → ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [map_int_cast_mul_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc, Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, h_loc_19311, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := scale_reduction_of_atlas _ _ _ (factorial_square_matrix_bound t) (card.trans le_add_self) pr.positive
    (pr.weighted_gram_sum_pos_def integral_realization ha free) (by
      rw [trace_sum, factorial_square_matrix_bound]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ integral_matrix_subring j := mem_self_intertwiners_iff.1
    (sum_mem fun i _ => mul_mem_intertwiners (pr.polarization_adjoint_integral integral_realization (ha i)) (ha i))
  have pull := pr.sum_transpose_aeval_mul integral_realization.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (factorial_square_matrix_bound t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x => p.exists_period_intertwiner p' (a := Φ x) (nsmul_mem (mul_mem_intertwiners (ha _)
    (mem_self_intertwiners_iff.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull, ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end NumberFieldEmbeddings_1
