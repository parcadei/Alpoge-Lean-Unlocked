import P.ExistsBoundedLocalIdealExpansion_M64586

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem theta_value_scalar_identity [NeZero m] (h : Adj_101 Ω) (hF : DifferentiablePointGerm Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : FiniteRelationWitnesses ν m) :
    ∃ c : ℂ, P b F = c • trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, lattice_translation_formula, smul_smul, ← determinant_product_equations_add, ← two_mul, ex_even_int, one_smul, add_comm]
  have h₁ : DifferentiablePointGerm Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => DifferentiablePointGerm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.trdeg_of_independent_coordinate_polynomials h _).smul _).smul _
  obtain ⟨u, hu⟩ := invariant_siegel_family_comparison_2 b
  have h₂ (l) : trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l)) • P b F := by
    rw [P, theta_series_translation, ← infinite_place_log_sum (fun c => ex (-2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [weierstrass_p_add, period_pair_smul_1, sym_add_right_1, sym_smul_right_2, ← sym_smul_left, Int.cast_natCast, hu, sym_lattice_embedding]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [valuation_polynomial_smul, lattice_translation_formula, smul_comm, smul_smul (ex (2 * _)), ← determinant_product_equations_add, weierstrass_p_add, sym_add_right_1]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.plane_interpolation_bound (h₁.trdeg_of_independent_coordinate_polynomials h (-field_range_le_of_ratios_generate b)) fun l => by
    have e := congrArg (trdeg_of_independent_coordinate_polynomials 1 (-field_range_le_of_ratios_generate b)) (h₂ l)
    rw [period_uniformization_comp, valuation_polynomial_smul, valuation_polynomial_smul, quadratic_exp_invariant_int_shift, smul_comm, ← inv_smul_eq_iff₀ (ex_pow_succ_ne_zero _)] at e
    rw [← e, period_uniformization_comp, add_comm, smul_smul, sym_skew (exists_kernel_vector_or_bounded_multiplier l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_pow_succ_ne_zero _), ← determinant_product_equations_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← valuation_polynomial_smul, ← hc, period_uniformization_comp, sym_neg_left, sym_self_eq_zero, add_neg_cancel, period_action_zero]
  simp [ex_zero_2]

omit [DecidableEq ν] in
theorem sym_rat_of_is_rat {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := sym_lattice_embedding l l'
  rw [← e, ← e', sym_smul_left, sym_smul_right_2] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem admissible_period_inv_smul {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem ex_pow_eq_imaginary_unit (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem automorphic_germ_approximation (h : Adj_101 Ω) {j : ℕ} (hF : DifferentiablePointGerm Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * EvenAutomorphicFunctionConditions Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * EvenAutomorphicFunctionConditions Ω (a + torsion_card_le_degree_pow 3 l)) = 1)
    (small : ∀ l, F (torsion_card_le_degree_pow 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := sym_rat_of_is_rat ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sum_relation_operators (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := theta_value_scalar_identity h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (exists_equivariant_coordinate_algebra_1 b)
  have u : IsRat (torsion_card_le_degree_pow 3 l) := admissible_period_inv_smul (is_rat_lattice_embedding l) three_ne_zero
  have h₁ : P b F (torsion_card_le_degree_pow 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (exists_equivariant_coordinate_algebra_1 b) (is_rat_lattice_embedding _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (is_rat_lattice_embedding _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (exists_equivariant_coordinate_algebra_1 b) ha) (int _ (is_rat_add ha (exists_equivariant_coordinate_algebra_1 b)))) hz)
    (phase (-1) (exists_equivariant_coordinate_algebra_1 b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (field_range_le_of_ratios_generate b) (torsion_card_le_degree_pow 3 l)) * ex ((1 : ℝ) * sym (field_range_le_of_ratios_generate b) (torsion_card_le_degree_pow 3 l)) = 1 := by
    simp [← determinant_product_equations_add, ex_zero_2]
  simp only [hc, Pi.smul_apply, smul_eq_mul, trdeg_of_independent_coordinate_polynomials, add_comm _ (field_range_le_of_ratios_generate b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (field_range_le_of_ratios_generate b) a) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b + a)) * (one + z * κ * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b + torsion_card_le_degree_pow 3 l) * h₂)

end

theorem Wei_100.even_weight_frame_estimate {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : Wei_100 N Ω 1 G) (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * EvenAutomorphicFunctionConditions Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * EvenAutomorphicFunctionConditions Ω (a + torsion_card_le_degree_pow 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • torsion_card_le_degree_pow (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := admissible_period_inv_smul ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (torsion_card_le_degree_pow 3 l₀) := admissible_period_inv_smul (is_rat_lattice_embedding l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow 3 l₀) (EvenAutomorphicFunctionConditions Ω) x ∈ R := by
    obtain ⟨q, e⟩ := sym_rat_of_is_rat c hx
    rw [trdeg_of_independent_coordinate_polynomials, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (is_rat_add hx c))
  have key := automorphic_germ_approximation (j := k + k + 1) (Q := P) (F := fun x => (κ * trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow 3 l₀) (EvenAutomorphicFunctionConditions Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (cartier_image_smul a' n)
  · obtain ⟨q, e⟩ := sym_rat_of_is_rat c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, trdeg_of_independent_coordinate_polynomials, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← determinant_product_equations_add]
    simp [ex_zero_2]
  · obtain ⟨f, f₁, f₂⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (torsion_card_le_degree_pow 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.integral_of_derivation_valuation_bounds
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, ex_pow_eq_imaginary_unit, mul_mul_mul_comm, ← determinant_product_equations_add, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = exists_kernel_vector_or_bounded_multiplier ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, period_pair_smul_1, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [trdeg_of_independent_coordinate_polynomials, smul_add, e, smul_add, automorphic_lattice_translate h, trdeg_of_independent_coordinate_polynomials.eq_1 _ _ G, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← determinant_product_equations_add, mul_left_comm κ, mul_pow, ex_pow_eq_imaginary_unit,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add, pow_succ, ← hn]
    congr 1
    refine ex_eq_of_sub_even ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [torsion_card_le_degree_pow, period_pair_smul_1, sym_smul_left, sym_smul_right_2, sym_lattice_embedding, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (admissible_period_inv_smul (admissible_period_inv_smul (is_rat_lattice_embedding l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end NumberFieldEmbeddings_1
