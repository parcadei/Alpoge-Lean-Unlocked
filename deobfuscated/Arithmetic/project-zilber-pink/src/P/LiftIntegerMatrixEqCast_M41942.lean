import P.IdealNormEqPowFinrank_M28434
import P.ExistsMatrixOfKernelAnnihilator_M60088
import P.UniformTestBounds_M83435

open scoped Kronecker
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Matrix number_field_prime_condition_33

namespace PrimeIdealArithmetic

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem integral_multiplication_kronecker_identity {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    cast_int_matrix K (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ integral_multiplication_matrix_1 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [exists_lift_of_reduction, cast_int_matrix, integral_multiplication_matrix_1, Matrix.one_apply]
  · simp [exists_lift_of_reduction, cast_int_matrix, integral_multiplication_matrix_1, Matrix.one_apply, h]

theorem lift_integer_matrix_eq_cast {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : exists_lift_of_reduction b (integer_matrix_to_field t) = cast_int_matrix ℚ (exists_lift_of_reduction ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [exists_lift_of_reduction, integer_matrix_to_field, cast_int_matrix, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem ring_hom_eq_basis_sum {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem multiplication_matrix_intertwining {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : integral_basis_matrix P ω τ f * integral_multiplication_matrix_1 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * integral_basis_matrix P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [integral_basis_matrix, integral_multiplication_matrix_1, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, ring_hom_eq_basis_sum ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end PrimeIdealArithmetic

open PrimeIdealArithmetic in
theorem number_field_prime_theorem : prime_arithmetic_condition_1 := by
  intro hprime aev_102 A 𝔽 _ _ ω E h_loc_15541 π ι _ S
  classical
  obtain ⟨P, h_arg_12500⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* prime_field_alg_closure P := Pair.exists_residue_specialization ⟨P, h_arg_12500⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_arg_12500
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := exists_card_quotient_eq_prime_pow (P : ℕ) τ
  obtain ⟨a, b, ha0, analytic_polynomial_condition_of_special_linear, h_loc_878, hva, hvb, h_mem_1638⟩ := exists_nonzero_pair_bounded_norm_valuation (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := exists_matrix_of_kernel_annihilator (P : ℕ) ω τ hf h_mem_1638
  set V := integral_basis_matrix (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [integer_matrix_to_field, h]
    rw [e, matrix_action_smul, one_matrix_action]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [integer_matrix_to_field, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, matrix_action_smul, one_matrix_action, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuation_nested_eval_le : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (cast_int_matrix ℚ (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (integer_matrix_to_field (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, lift_integer_matrix_eq_cast ω E.b_eq]
  have hstab : ∀ c, UniformTestBounds X (integral_multiplication_matrix_1 ω c) := by
    intro c
    rw [UniformTestBounds, ← integral_multiplication_kronecker_identity]
    refine (A.relation_bound_map_int_matrix P _ _).1.trans ?_
    rw [valuation_nested_eval_le]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_loc_14589 : ∀ c : 𝓞 𝔽, c ≠ 0 → Fin_101.eta_100 X - Fin_101.eta_100 (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S := by
    intro c hc
    have h2 := (A.relation_bound_map_int_matrix P (exists_lift_of_reduction ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuation_nested_eval_le, smul_eq c hc, integral_multiplication_kronecker_identity] at h2
    have hidx := aev_102 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : Fin_101.eta_100 X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c))).toReal +
        Fin_101.eta_100 (X.map ((1 : Matrix ι ι (prime_field_alg_closure P)) ⊗ₖ integral_multiplication_matrix_1 ω c)) := by
      rw [Fin_101.eta_100, hsplit, ENNReal.toReal_add (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (Fin_101.rel_ne_top_of_generic_fiberwise _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * Fin_101.eta_100 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_loc_13050 : Fin_101.eta_100 X = (finrank ℚ 𝔽 : ℝ) * Fin_101.eta_100 S := by
    rw [hX, A.eventually_exists_bounded_ratio_multiplier_1, E.st.eta_100, Fintype.card_fin]
  have h_le_5901 : 0 ≤ Fin_101.eta_100 S := ENNReal.toReal_nonneg
  have height_bihomogeneous_le : ∀ i : ℕ, Fin_101.eta_100 (X.map (basis_image_matrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [basis_image_matrix, residue_basis_matrix, hτ]
    | succ i ih =>
      rw [← ih, ← h_loc_15541 P (basis_image_matrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [basis_image_matrix, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (exists_distinguishing_frobenius_element (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (exists_distinguishing_frobenius_element (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := rank_kronecker_map_eq_sum (integral_multiplication_matrix_1 (K := prime_field_alg_closure P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (multiplication_matrix_intertwining ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, Fin_101.eta_100 (X.map (basis_image_matrix ι (V i))) = L := fun i => height_bihomogeneous_le i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have polynomial_degree_condition_holds_11 : V * integral_multiplication_matrix_1 (K := prime_field_alg_closure P) ω a = 0 := by
    rw [hV, multiplication_matrix_intertwining, h_loc_878]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have height_linear_forms_le := rank_kronecker_map_le V X polynomial_degree_condition_holds_11 (hstab a)
  have hca := h_loc_14589 a ha0
  have hei_109 := rank_kronecker_map_mono X C V hC
  have hcb := h_loc_14589 b analytic_polynomial_condition_of_special_linear
  have h_loc_13830 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_loc_16412 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast eq_zero_of_rat_mul_integral
  show Fin_101.eta_100 (X.map (residue_basis_matrix ω ⟨P, h_arg_12500⟩ ι)) = Fin_101.eta_100 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * Fin_101.eta_100 S := by nlinarith
  have h2 : (f : ℝ) * Fin_101.eta_100 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end w_arith.AllDegreesForm_1
