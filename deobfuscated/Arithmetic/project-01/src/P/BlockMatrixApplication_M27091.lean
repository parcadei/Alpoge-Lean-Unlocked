import P.PeriodMatrixRelation_M51755
import P.FiniteOrderSymmetricPhase_M75857

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def period_linear_map_1 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem block_matrix_application (a : V (Fin g)) :
    Sum.elim (period_linear_map_1 Φ a).1 (period_linear_map_1 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem exists_lattice_image (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', period_linear_map_1 Φ (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (block_matrix_application Φ _) (.inl i)).trans (by simp [exists_kernel_vector_or_bounded_multiplier, mulVec, dotProduct])
  · exact (congrFun (block_matrix_application Φ _) (.inr i)).trans (by simp [exists_kernel_vector_or_bounded_multiplier, mulVec, dotProduct])

theorem period_vector_map_eq_mul_vec {A : Matrix (Fin h) (Fin g) ℂ} (e : A * period_matrix_1 Ω = period_matrix_1 W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : eve_101 W (period_linear_map_1 Φ a) = A *ᵥ eve_101 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      eve_101 X a = period_matrix_1 X *ᵥ complex_of_rooted_direction_system (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, block_matrix_application, ← mulVec_mulVec]
  congr 1
  ext i
  simp [complex_of_rooted_direction_system, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem exists_symmetric_index_preserving_min (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem sum_sym_pairing_eq_square_mul {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (period_linear_map_1 (Φ i) a) (period_linear_map_1 (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [exists_symmetric_index_preserving_min, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exists_symmetric_index_preserving_min, block_matrix_application, block_matrix_application, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem period_matrix_relation_1.exists_finite_order_relation_expansion (s : period_matrix_relation_1 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : FiniteRelationWitnesses (Fin g) (2 * k) → ℂ) (s : _ → Fin r → FiniteRelationWitnesses (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * theta_coefficient M Ω b = ∑ d, u d * ∏ i, theta_coefficient (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (normalized_point_ne_zero hW even_two two_ne_zero 0)
  rw [generic_point_eq_orbit_eval hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • period_linear_map_1 (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, sym_smul_left, sym_smul_right_2, ← Finset.mul_sum, sum_sym_pairing_eq_square_mul hΦ]
    field_simp
  have integral_of_derivation_valuation_bounds := DifferentiablePointGerm.witt_filtration_finset_prod h_mem_2487 (fun _ => hW) (fun _ => hW.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials hW (field_range_le_of_ratios_generate β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, scale_estimate_real_smul, period_vector_map_eq_mul_vec _ (hA i), smul_mulVec]; rfl) form
  choose c hc using exists_smul_translate_of_periodic (m := 2 * k) h_mem_2487 (even_two_mul k) integral_of_derivation_valuation_bounds fun l => funext fun x => by
    obtain ⟨w, hw⟩ := invariant_siegel_family_comparison_2 β
    have shift (i) : trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions W) (T i (x + ((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l)) (T i x) : ℝ)) * trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions W) (T i x) := by
      obtain ⟨l', e⟩ := exists_lattice_image (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, period_pair_smul_1]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, automorphic_lattice_translate hW, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← determinant_product_equations_add, ← sym_smul_left,
        show (2 : ℝ) • field_range_le_of_ratios_generate β = exists_kernel_vector_or_bounded_multiplier w from hw, sym_lattice_embedding, one_mul]
      congr 1
      refine ex_eq_of_sub_even (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [trdeg_of_independent_coordinate_polynomials, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← ex_sum, ← mul_assoc, ← determinant_product_equations_add,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, ex_zero_2, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sum_relation_operators (m := 2 * k) (F := fun a => ∏ i, trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : FiniteRelationWitnesses (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : FiniteRelationWitnesses (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate β) (EvenAutomorphicFunctionConditions W) (T i (field_range_le_of_ratios_generate b - field_range_le_of_ratios_generate e + exists_kernel_vector_or_bounded_multiplier (up d))) = u * theta_coefficient (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := exists_lattice_image (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert weight_eq_mul_theta_coefficient hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [torsion_card_le_degree_pow, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, weierstrass_p_add, weierstrass_p_add, period_pair_smul_1, period_pair_smul_1, period_pair_smul_1,
      integral_generator_mod_prime, integral_generator_mod_prime]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (field_range_le_of_ratios_generate b - field_range_le_of_ratios_generate e) := by simpa [sub_eq_add_neg] using is_rat_add (exists_equivariant_coordinate_algebra_1 b) (cartier_image_smul (exists_equivariant_coordinate_algebra_1 e) (-1))
  refine ⟨_, s, fun d => (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 e) rat (-1)).mul
    ((finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 e) (is_rat_lattice_embedding (up d)) (-2)).mul ((finite_order_symmetric_phase ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((finite_order_exp_integer_sym (is_rat_lattice_embedding (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (field_range_le_of_ratios_generate b - field_range_le_of_ratios_generate e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trdeg_of_independent_coordinate_polynomials.eq_1 1 (exists_kernel_vector_or_bounded_multiplier _), trdeg_of_independent_coordinate_polynomials.eq_1 1 (field_range_le_of_ratios_generate e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← determinant_product_equations_add, neg_mul, neg_add_cancel, ex_zero_2, one_mul, theta_coefficient]

end NumberFieldEmbeddings_1
