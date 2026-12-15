import P.PolynomialDimensionBound_M41282
import P.PeriodMatrixMulVecInt_M25111
import P.DifferentiableThetaValue_M12865

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private the_103 from P.PeriodMatrixMulVecInt_M25111
open private normalized_point_smul from P.AdjointOrbitDenominatorBound_M40408

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier m)
include hs ht

private theorem aut_101 (h : Adj_101 Ω') {c : ℂ} (k : ∀ a, EvenAutomorphicFunctionConditions Ω' (S a) = c * EvenAutomorphicFunctionConditions Ω a) (a : V (Fin g)) :
    trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω') (S a) = c * ex (sym (S t) t) * trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω) a := by
  have e₁ := theta_lattice_translation_eq_phase_mul (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [glued_value_none h.1, glued_value_none h.1, period_pair_smul_1, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add]
  congr 1
  refine ex_eq_of_sub_even (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [sym_add_left_2, sym_smul_left, sym_smul_right_2, sym_self_eq_zero, sym_skew (a := exists_kernel_vector_or_bounded_multiplier m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem sym_100 {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier u)
    (he : S e = e + (4 : ℝ) • exists_kernel_vector_or_bounded_multiplier v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (exists_kernel_vector_or_bounded_multiplier m) (exists_kernel_vector_or_bounded_multiplier u) + 4 * sym (exists_kernel_vector_or_bounded_multiplier m) (exists_kernel_vector_or_bounded_multiplier v) + sym (exists_kernel_vector_or_bounded_multiplier v) (exists_kernel_vector_or_bounded_multiplier u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [sym_add_left_2, sym_add_right_1, sym_smul_left, sym_smul_right_2, sym_self_eq_zero, sym_skew (b := t) (a := exists_kernel_vector_or_bounded_multiplier _)]
      at e₁ ⊢
    linarith
  simp only [sym_lattice_embedding] at key
  exact ex_eq_of_sub_even _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem exi_131 {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0)
    (hM : differential_dimension_bound g ∣ M) (h : Adj_101 Ω') {κ : ℂ} (e : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, eve_101 Ω' (S a) = N *ᵥ eve_101 z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (torsion_card_le_degree_pow M l) = torsion_card_le_degree_pow M l + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier m := by
  obtain ⟨T, -, wed_100⟩ := exists_period_preserving_linear_equiv z M₀ hM h e
  obtain ⟨P, hP⟩ := z.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := h.exists_continuous_linear_equiv_uniformization
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : eve_101 Ω' (S a) = T (eve_101 z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, exi_110 2 z.Ω a = c • exi_110 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := wed_100 (eve_101 z.Ω a)
    rw [z.exi_130.four_tuple_congr, h.four_tuple_congr, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_pow_succ_ne_zero _)]⟩
  have mat_110 {W : Matrix (Fin g) (Fin g) ℂ} (hW : Adj_101 W) (a) : exi_110 2 W ((2 : ℝ)⁻¹ • a) = exi_109 2 W a := funext fun b => by
    rw [generic_point_eq_orbit_eval hW, ComplexArithmetic.K.exi_110, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (torsion_card_le_degree_pow M l) = torsion_card_le_degree_pow M l + (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • torsion_card_le_degree_pow M l)
    rw [map_smul, mat_110 z.exi_130, mat_110 h] at hc
    have c₀ : c ≠ 0 := fun q => normalized_point_ne_zero z.exi_130 even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [normalized_point_smul z.exi_130 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (lattice_embedding_smul h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := the_103 z.exi_130 h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [torsion_card_le_degree_pow, period_pair_smul_1, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [weierstrass_p_add, period_pair_smul_1, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, sym_add_left_2]; ring) (fun _ _ _ => by simp [sym_smul_left, mul_sub])
    (fun _ _ _ => by simp only [map_add, sym_add_right_1]; ring) fun _ _ _ => by simp [sym_smul_right_2, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (lin_102 (N := B.flip b) fun l =>
    LinearMap.congr_fun (lin_102 (N := B (exists_kernel_vector_or_bounded_multiplier l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem exi_124 {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : differential_dimension_bound g ∣ M) (h : Adj_101 Ω') {κ : ℂ} (e : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, exi_109 M z.Ω a = κ • exi_109 M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := exi_131 z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.exi_130.sym_101 h S.toLinearMap N hN hs fun l => by
    simpa only [torsion_card_le_degree_pow, period_pair_smul_1, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have sta_101 := (z.exi_130.aut_100 h M₀ κ).1 (funext fun b => by
    simpa [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2, theta_coefficient] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (torsion_card_le_degree_pow M l)) (torsion_card_le_degree_pow M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero z.exi_130 even_two two_ne_zero (torsion_card_le_degree_pow M l))
    rw [generic_point_eq_orbit_eval z.exi_130, trdeg_of_independent_coordinate_polynomials] at hb
    replace hb := right_ne_zero_of_mul hb
    have antilinear_part_eq : field_range_le_of_ratios_generate b = (2 * j : ℝ) • torsion_card_le_degree_pow M (up b) := by
      rw [integral_generator_mod_prime, torsion_card_le_degree_pow, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : torsion_card_le_degree_pow M l + field_range_le_of_ratios_generate b = torsion_card_le_degree_pow M (l + (2 * j : ℤ) • up b) := by
      rw [antilinear_part_eq, torsion_card_le_degree_pow, torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, wed_100⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := aut_101 (S := S.toLinearMap) hs hw h hc 0
    have e₂ := sym_100 (S := S.toLinearMap) hs hm (integral_generator_mod_prime b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, antilinear_part_eq, map_smul, wed_100, period_pair_smul_1, Int.cast_natCast]
      module)
    have e₃ : EvenAutomorphicFunctionConditions z.Ω (torsion_card_le_degree_pow M _) = _ := sta_101 (l + (2 * j : ℤ) • up b)
    simp only [map_zero, trdeg_of_independent_coordinate_polynomials, sym_zero_1, Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul, zero_add] at e₁
    rw [← torsion_card_le_degree_pow, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, generic_point_eq_orbit_eval z.exi_130, generic_point_eq_orbit_eval h, integral_generator_mod_prime, smul_eq_mul]
  exact ((congrArg (κ * ·) (aut_101 (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem the_100 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : Der_100 g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : differential_dimension_bound g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : Adj_101 Ω) (h' : Adj_101 Ω')
    (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω)) (hy' : is_etale_polynomial_presentation i y (theta_value_at_level M Ω'))
    {G : MvPolynomial (Der_100 g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (the_102 M Ω z) G = 0) ↔ ∀ z, eval (the_102 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : FiniteRelationWitnesses (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = complex_relation_coefficient b := by
    rw [map_pow, hζ, complex_relation_coefficient, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : Adj_101 W) {κ : ℂ} (e : theta_value_at_level M W = κ • (i ∘ y)) :
      theta_coefficient M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [theta_value_factorization hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, theta_coefficient, mul_div_cancel_left₀ _ (show complex_relation_coefficient b ≠ 0 from ex_pow_succ_ne_zero _)]
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hy
  obtain ⟨κ', h_arg_5761, e'⟩ := hy'
  have sta_101 : theta_coefficient M Ω = (κ / κ') • theta_coefficient M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ h_arg_5761]
  obtain ⟨T, hT⟩ := exi_124 ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, infinite_place_bounds_1, null h e⟩ M₀ h₄ hM h' sta_101
  have key (a) : eval (the_102 M Ω (eve_101 Ω a)) G = 0 ↔ eval (the_102 M Ω' (eve_101 Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := normalized_point_identity (M := M) h' (T a)
    have e₁ : the_102 M Ω (eve_101 Ω a) = (d * (κ / κ') / d') • the_102 M Ω' (eve_101 Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show exi_109 M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, eval_smul_of_homogeneous_ternary hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero infinite_place_bounds_1 h_arg_5761)) d₀'))]
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := h'.exists_continuous_linear_equiv_uniformization
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (the_102 M Ω' z) G = 0)).symm)

end NumberFieldEmbeddings_1
