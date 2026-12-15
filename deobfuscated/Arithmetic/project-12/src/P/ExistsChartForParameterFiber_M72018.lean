import P.NumberFieldCoordinateConditions_M85346

noncomputable section

namespace w_arith.BaseValGeom

open Classical w_arith.PolyValuations Polynomial IntermediateField Module

namespace number_field_valuation_of_dedekind

theorem lex_value_reconstruction (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem weight_le_of_valuation_le (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem mul_103 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  change -(ofLex (Multiplicative.toAdd a + Multiplicative.toAdd b)).2 = _
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  simp only [sum_109, one_ne_zero, ↓reduceDIte]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem place_value_eq_order_embedding {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (hg : g ≠ 0) :
    u g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -sum_109 (u g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h := lex_value_reconstruction (u g) ((Valuation.ne_zero_iff u).mpr hg)
  rwa [hu.1 g] at h

theorem valuation_entry_le_factor_mul_norm_sq {u : Valuation F Γ} (hu : Place_1 K u) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    u g ≤ u h ↔ sum_109 (u h) ≤ sum_109 (u g) := by
  have e1 := place_value_eq_order_embedding hu hg
  have e2 := place_value_eq_order_embedding hu hh
  constructor
  · intro h1
    rw [e1, e2, weight_le_of_valuation_le] at h1
    omega
  · intro h1
    rw [e1, e2, weight_le_of_valuation_le]
    omega

theorem valuation_algebra_map_eq_one_of_place {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [place_value_eq_order_embedding hu h0, hu.2 c]
  rfl

theorem place_algebra_map_le_one_1 {u : Valuation F Γ} (hu : Place_1 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [valuation_algebra_map_eq_one_of_place hu hc]

theorem valuation_lt_one_iff_order_pos_2 {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (hg : g ≠ 0) :
    u g < 1 ↔ 0 < sum_109 (u g) := by
  have h2 : u 1 ≤ u g ↔ sum_109 (u g) ≤ sum_109 (u 1) := valuation_entry_le_factor_mul_norm_sq hu one_ne_zero hg
  rw [map_one, order_one_of_is_big_o] at h2
  rw [← not_le, h2]
  omega

theorem sum_compl_map_mul {u : Valuation F Γ} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    sum_109 (u (g * h)) = sum_109 (u g) + sum_109 (u h) := by
  rw [map_mul, mul_103 ((Valuation.ne_zero_iff u).mpr hg) ((Valuation.ne_zero_iff u).mpr hh)]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def lam {x : F} (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval x) (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    exact nonZeroDivisors.ne_zero hP
      ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))))

theorem lambda_injective {x : F} (hx : Transcendental K x) : Function.Injective (lam hx) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp hx)

theorem lam_algebra_map {x : F} (hx : Transcendental K x) (P : K[X]) :
    lam hx (algebraMap K[X] (RatFunc K) P) = aeval x P := by
  have h := RatFunc.liftAlgHom_apply_div (K := K) (aeval x)
    (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hP
        ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero])))) P 1
  simp only [map_one, div_one] at h
  exact h

theorem eval_transcendental_variable {x : F} (hx : Transcendental K x) : lam hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, lam_algebra_map, aeval_X]

theorem rat_func_embedding_const {x : F} (hx : Transcendental K x) (c : K) :
    lam hx (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact AlgHom.commutes _ _

theorem lam_eq_num_div_denom {x : F} (hx : Transcendental K x) (r : RatFunc K) :
    lam hx r = aeval x r.num / aeval x r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, lam_algebra_map, lam_algebra_map]

theorem aeval_ne_zero_of_transcendental_of_eval_zero_ne {x : F} (hx : Transcendental K x) {P : K[X]} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))

theorem component_nat_degree_bounds (P Q W : K[X]) (hQ : Q ≠ 0) (hW : W.natDegree ≤ 1) :
    P ^ 2 + W * P * Q - X ^ 3 * Q ^ 2 ≠ 0 := by
  intro h
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 3 + 2 * Q.natDegree := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X_pow, natDegree_pow]
  have hL : P ^ 2 + W * P * Q = X ^ 3 * Q ^ 2 := by linear_combination h
  have h2 : (P ^ 2).natDegree = 2 * P.natDegree := by rw [natDegree_pow]
  have h3 : (W * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree := by
    calc (W * P * Q).natDegree ≤ (W * P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ W.natDegree + P.natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := W) (q := P); omega
      _ ≤ _ := by omega
  rcases lt_or_ge (W * P * Q).natDegree (P ^ 2).natDegree with hlt | has_independent_restrictions
  · have := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hL, hR, h2] at this
    omega
  · have := natDegree_add_le (P ^ 2) (W * P * Q)
    rw [hL, hR, max_eq_right has_independent_restrictions] at this
    omega

variable {D : Derivation K F F} {α : K} {x y : F}

theorem second_not_rational (hd : TateNormalFormCoordinates D α x y) (r : RatFunc K) : lam hd.free r ≠ y := by
  intro hr
  have h1 : r ^ 2 + (algebraMap K (RatFunc K) α * RatFunc.X + 1) * r - RatFunc.X ^ 3 = 0 := by
    apply lambda_injective hd.free
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, eval_transcendental_variable, hr]
    linear_combination hd.eq
  have hQ : r.denom ≠ 0 := r.denom_ne_zero
  have hQ' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
    simpa using hQ
  apply component_nat_degree_bounds r.num r.denom (C α * X + 1) hQ (by compute_degree)
  apply (IsFractionRing.injective K[X] (RatFunc K))
  rw [← RatFunc.num_div_denom r] at h1
  field_simp at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  simp only [RatFunc.algebraMap_eq_C] at h1 ⊢
  linear_combination h1

theorem alg_100 (hd : TateNormalFormCoordinates D α x y) (a b : RatFunc K)
    (h : lam hd.free a + lam hd.free b * y = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero_iff _ (lambda_injective hd.free)).mp h, rfl⟩
  · exfalso
    apply second_not_rational hd (-a / b)
    have hb' : lam hd.free b ≠ 0 := (map_ne_zero_iff _ (lambda_injective hd.free)).mpr hb
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h

theorem affine_derivative_ne_zero [CharZero K] (hd : TateNormalFormCoordinates D α x y) : 2 * y + algebraMap K F α * x + 1 ≠ 0 := by
  intro h
  have := (alg_100 hd (algebraMap K (RatFunc K) α * RatFunc.X + 1) 2
    (by simp only [map_add, map_mul, AlgHom.commutes, eval_transcendental_variable, map_one, map_ofNat]
        linear_combination h)).2
  exact two_ne_zero this

theorem derivation_y_eq [CharZero K] (hd : TateNormalFormCoordinates D α x y) : D y = 3 * x ^ 2 - algebraMap K F α * y := by
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field] at h
  apply mul_left_cancel₀ (affine_derivative_ne_zero hd)
  push_cast at h
  linear_combination h
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem is_unit_of_specialized_block_matrix (hd : TateNormalFormCoordinates D α x y) (g : F) :
    ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y := by
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [eval_transcendental_variable, rat_func_embedding_const]
  let S : Subalgebra K F :=
    { carrier := {g | ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * RatFunc.X ^ 3,
          a * d + b * c - b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1), ?_⟩
        simp only [map_add, map_mul, map_sub, map_pow, eval_transcendental_variable, hW]
        linear_combination (lam hd.free b * lam hd.free d) * hd.eq
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap K (RatFunc K) c, 0, by simp [rat_func_embedding_const]⟩ }
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : lam hd.free a + lam hd.free b * y = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    have hc : lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y ≠ 0 := by
      intro h1
      obtain ⟨h2, h3⟩ := alg_100 hd _ _ h1
      have hb : b = 0 := neg_eq_zero.mp h3
      rw [hb, zero_mul, sub_zero] at h2
      apply h0
      rw [h2, hb]
      simp
    have hN : lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) = (lam hd.free a + lam hd.free b * y) *
        (lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
          lam hd.free (-b) * y) := by
      simp only [map_sub, map_mul, map_pow, map_neg, eval_transcendental_variable, hW]
      linear_combination (lam hd.free b) ^ 2 * hd.eq
    refine ⟨(a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) /
        (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      -b / (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      ?_⟩
    rw [map_div₀, map_div₀, hN, div_mul_eq_mul_div, ← add_div]
    field_simp
    rw [eq_comm, div_self]
    rwa [mul_comm y]
  have hle : K⟮x, y⟯ ≤ S.toIntermediateField hinv := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨RatFunc.X, 0, by simp [eval_transcendental_variable]⟩
    · exact ⟨0, 1, by simp⟩
  have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
  obtain ⟨a, b, h⟩ := hle hg
  exact ⟨a, b, h⟩

def pow_100 (r : RatFunc K) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative r.num) * algebraMap K[X] (RatFunc K) r.denom -
    algebraMap K[X] (RatFunc K) r.num * algebraMap K[X] (RatFunc K) (derivative r.denom)) /
    algebraMap K[X] (RatFunc K) r.denom ^ 2

theorem rat_func_derivation_chain_rule_1 {x : F} (hx : Transcendental K x) (D : Derivation K F F) (r : RatFunc K) :
    D (lam hx r) = lam hx (pow_100 r) * D x := by
  have hQ : aeval x r.denom ≠ 0 := aeval_ne_zero_of_transcendental_of_eval_zero_ne hx r.denom_ne_zero
  rw [lam_eq_num_div_denom, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [pow_100, map_div₀, map_sub, map_mul, map_pow, lam_algebra_map, smul_eq_mul]
  field_simp

theorem different_bound_zero_1 [CharZero K] (r : RatFunc K) (h : pow_100 r = 0) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hQ : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by simpa using r.denom_ne_zero
  have h1 : derivative r.num * r.denom - r.num * derivative r.denom = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [pow_100, div_eq_zero_iff] at h
    rcases h with h | h
    · simpa [map_sub, map_mul] using h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hQ
  have h2 : r.denom ∣ derivative r.denom * r.num :=
    ⟨derivative r.num, by linear_combination -h1⟩
  have h3 : r.denom ∣ derivative r.denom :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right h2
  have h4 : derivative r.denom = 0 := Polynomial.dvd_derivative_iff.mp h3
  have h5 : derivative r.num = 0 := by
    rw [h4, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right r.denom_ne_zero
  have abv_100 := Polynomial.derivative_eq_zero.mp h5
  have h7 := Polynomial.derivative_eq_zero.mp h4
  have h_loc_9582 : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h7
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [h_loc_9582, eq_C_of_natDegree_eq_zero abv_100, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem eq_zero_of_square_mul_cubic (P Q f : K[X]) (c : K) (hQ : Q ≠ 0) (hf : f.natDegree = 3)
    (h : P ^ 2 * f = C c * Q ^ 2) : P = 0 := by
  by_contra hP
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    omega
  have hL : (P ^ 2 * f).natDegree = 2 * P.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hP) eq_zero_of_rat_mul_integral, natDegree_pow, hf]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ hP) eq_zero_of_rat_mul_integral h
  · have hR : (C c * Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [natDegree_C_mul hc, natDegree_pow]
    rw [h, hR] at hL
    omega

theorem different_bound_zero : pow_100 (0 : RatFunc K) = 0 := by simp [pow_100]

theorem smul_eq_zero_of_mem_kernel [CharZero K] (hd : TateNormalFormCoordinates D α x y) (g : F) (hg : D g = 0) :
    ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := is_unit_of_specialized_block_matrix hd g
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [eval_transcendental_variable, rat_func_embedding_const]
  have he := affine_derivative_ne_zero hd
  have key : lam hd.free (pow_100 a * (algebraMap K (RatFunc K) α * RatFunc.X + 1) +
      2 * RatFunc.X ^ 3 * pow_100 b + 3 * RatFunc.X ^ 2 * b) +
      lam hd.free (2 * pow_100 a - (algebraMap K (RatFunc K) α * RatFunc.X + 1) * pow_100 b -
        algebraMap K (RatFunc K) α * b) * y = 0 := by
    rw [← hg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, rat_func_derivation_chain_rule_1 hd.free D, hd.field, derivation_y_eq hd,
      map_mul, map_sub, map_pow, map_ofNat, eval_transcendental_variable, hW, AlgHom.commutes]
    linear_combination (-2 * lam hd.free (pow_100 b)) * hd.eq
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := alg_100 hd _ _ key
  have K1 := congrArg (lam hd.free) shifted_commutator_sandwich_eq_zero
  have K2 := congrArg (lam hd.free) mul_106
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, eval_transcendental_variable, hW, AlgHom.commutes,
    map_zero] at K1 K2
  have h4 : D (4 : F) = 0 := by
    have := D.map_algebraMap (4 : K)
    rwa [map_ofNat] at this
  have hD0 : D (lam hd.free (b ^ 2 * ((algebraMap K (RatFunc K) α * RatFunc.X + 1) ^ 2 +
      4 * RatFunc.X ^ 3))) = 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, hW, eval_transcendental_variable]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_mul, smul_eq_mul,
      nsmul_eq_mul, rat_func_derivation_chain_rule_1 hd.free D, hd.field, Derivation.map_algebraMap, map_ofNat,
      Derivation.map_one_eq_zero, h4]
    push_cast
    linear_combination (4 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b) * K1 -
      (2 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b * (algebraMap K F α * x + 1)) * K2
  rw [rat_func_derivation_chain_rule_1 hd.free D, hd.field] at hD0
  have hr := (map_eq_zero_iff _ (lambda_injective hd.free)).mp ((mul_eq_zero.mp hD0).resolve_right he)
  obtain ⟨c, hc⟩ := different_bound_zero_1 _ hr
  have hb : b = 0 := by
    have hQ' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := by simpa using b.denom_ne_zero
    have exists_mvpolynomial_of_bivariate : b.num ^ 2 * ((C α * X + 1) ^ 2 + 4 * X ^ 3) = C c * b.denom ^ 2 := by
      apply RatFunc.algebraMap_injective K
      rw [← RatFunc.num_div_denom b] at hc
      field_simp at hc
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [RatFunc.algebraMap_eq_C] at hc
      linear_combination hc
    have := eq_zero_of_square_mul_cubic _ _ _ c b.denom_ne_zero (by compute_degree!) exists_mvpolynomial_of_bivariate
    exact RatFunc.num_eq_zero_iff.mp this
  subst hb
  have ha : pow_100 a = 0 := by
    have : (2 : RatFunc K) * pow_100 a = 0 := by
      simp only [different_bound_zero, mul_zero, sub_zero] at mul_106
      linear_combination mul_106
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := different_bound_zero_1 a ha
  exact ⟨c, by simp [rat_func_embedding_const]⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_finset_valuation_bound_of_mem_adjoin {u : Valuation F Γ} (hu : Place_1 K u) {p q : F} (hp : u p ≤ 1) (hq : u q ≤ 1) :
    ∀ a ∈ Algebra.adjoin K {p, q}, u a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => exact place_algebra_map_le_one_1 hu c
  | add a b _ _ ha hb => exact (u.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem derivation_adjoin_mem (D : Derivation K F F) {p q : F} (hp : D p ∈ Algebra.adjoin K {p, q})
    (hq : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ a ∈ Algebra.adjoin K {p, q}, D a ∈ Algebra.adjoin K {p, q} := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem exists_affine_remainder {p q : F} (p0 q0 : K) :
    ∀ a ∈ Algebra.adjoin K {p, q}, ∃ c : K, ∃ A ∈ Algebra.adjoin K {p, q},
      ∃ B ∈ Algebra.adjoin K {p, q},
      a = algebraMap K F c + (p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨p0, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨q0, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    exact ⟨c + c', A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [map_add]; ring⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    refine ⟨c * c', A * (algebraMap K F c' + (p - algebraMap K F p0) * A' +
        (q - algebraMap K F q0) * B') + algebraMap K F c * A',
      add_mem (mul_mem hA hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hA'),
      B * (algebraMap K F c' + (p - algebraMap K F p0) * A' + (q - algebraMap K F q0) * B') +
        algebraMap K F c * B',
      add_mem (mul_mem hB hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hB'), ?_⟩
    rw [map_mul]
    ring

theorem mul_lt_one_of_lt_of_le_1 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem valuation_le_one_of_sub_constant {u : Valuation F Γ} (hu : Place_1 K u) {p : F} {p0 : K}
    (h : u (p - algebraMap K F p0) ≤ 1) : u p ≤ 1 := by
  have e : p = (p - algebraMap K F p0) + algebraMap K F p0 := by ring
  rw [e]
  exact (u.map_add _ _).trans (max_le h (place_algebra_map_le_one_1 hu p0))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_chart_for_parameter_fiber {u : Valuation F Γ} (hu : Place_1 K u) (D : Derivation K F F) {p q π : F}
    {p0 q0 : K} (mat_106 : u (p - algebraMap K F p0) < 1) (h_loc_8304 : u (q - algebraMap K F q0) < 1)
    (uniformizer_ne_zero_1 : π ≠ 0) (hπ : u π < 1) {S1 T1 paired_coordinate_locus_1 adjoint_translation_formula : F}
    (hS1 : S1 ∈ Algebra.adjoin K {p, q}) (pol_110 : T1 ∈ Algebra.adjoin K {p, q})
    (hS2 : paired_coordinate_locus_1 ∈ Algebra.adjoin K {p, q}) (polynomial_relation_iff : adjoint_translation_formula ∈ Algebra.adjoin K {p, q})
    (hu1 : u S1 = 1) (hu2 : u paired_coordinate_locus_1 = 1)
    (h1 : (p - algebraMap K F p0) * S1 = π * T1) (h2 : (q - algebraMap K F q0) * paired_coordinate_locus_1 = π * adjoint_translation_formula)
    (h_loc_19293 : ∀ g, ∃ a ∈ Algebra.adjoin K {p, q}, ∃ b ∈ Algebra.adjoin K {p, q}, g = a / b)
    (h_loc_6066 : D p ∈ Algebra.adjoin K {p, q}) (h_ne_zero_248 : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hle := exists_finset_valuation_bound_of_mem_adjoin hu (valuation_le_one_of_sub_constant hu mat_106.le) (valuation_le_one_of_sub_constant hu h_loc_8304.le)
  have hm : ∀ a ∈ Algebra.adjoin K {p, q}, u a < 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a * s = π * a' := by
    intro a ha hlt
    obtain ⟨c, A, hA, B, hB, rfl⟩ := exists_affine_remainder p0 q0 a ha
    have hc : c = 0 := by
      by_contra hc
      have h_mem_588 : u ((p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B) < 1 := by
        apply lt_of_le_of_lt (u.map_add _ _)
        apply max_lt
        · rw [map_mul]; exact mul_lt_one_of_lt_of_le_1 mat_106 (hle A hA)
        · rw [map_mul]; exact mul_lt_one_of_lt_of_le_1 h_loc_8304 (hle B hB)
      have nonvanishing_on_closed_ball_of_frequently : u (algebraMap K F c) < 1 := by
        have e : algebraMap K F c = (algebraMap K F c + (p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) - ((p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) := by ring
        rw [e]
        exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt h_mem_588)
      rw [valuation_algebra_map_eq_one_of_place hu hc] at nonvanishing_on_closed_ball_of_frequently
      exact lt_irrefl _ nonvanishing_on_closed_ball_of_frequently
    subst hc
    refine ⟨T1 * A * paired_coordinate_locus_1 + adjoint_translation_formula * B * S1,
      add_mem (mul_mem (mul_mem pol_110 hA) hS2) (mul_mem (mul_mem polynomial_relation_iff hB) hS1),
      S1 * paired_coordinate_locus_1, mul_mem hS1 hS2, by rw [map_mul, hu1, hu2, one_mul], ?_⟩
    rw [map_zero, zero_add]
    linear_combination (A * paired_coordinate_locus_1) * h1 + (B * S1) * h2
  have finite_criterion_of_specialization : ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 → 0 ≤ sum_109 (u b) := fun b hb analytic_polynomial_condition_of_special_linear => by
    have h := (valuation_entry_le_factor_mul_norm_sq hu analytic_polynomial_condition_of_special_linear one_ne_zero).mp (by rw [map_one]; exact hle b hb)
    rwa [map_one, order_one_of_is_big_o] at h
  have h_loc_24214 : 0 < sum_109 (u π) := (valuation_lt_one_iff_order_pos_2 hu uniformizer_ne_zero_1).mp hπ
  have hdesc : ∀ n : ℕ, ∀ a ∈ Algebra.adjoin K {p, q}, ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 →
      sum_109 (u b) ≤ n → u (a / b) ≤ 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a / b = a' / s := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb analytic_polynomial_condition_of_special_linear hn _
      refine ⟨a, ha, b, hb, ?_, rfl⟩
      apply le_antisymm (hle b hb)
      have := (valuation_entry_le_factor_mul_norm_sq hu one_ne_zero analytic_polynomial_condition_of_special_linear).mpr (by rw [map_one, order_one_of_is_big_o]; omega)
      rwa [map_one] at this
    | succ n ih =>
      intro a ha b hb analytic_polynomial_condition_of_special_linear hn hab
      by_cases hb1 : u b = 1
      · exact ⟨a, ha, b, hb, hb1, rfl⟩
      have h_lt_1062 : u b < 1 := lt_of_le_of_ne (hle b hb) hb1
      obtain ⟨b', hb', s, hs, hus, hbs⟩ := hm b hb h_lt_1062
      have hs0 : s ≠ 0 := by
        intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
      have h_ne_zero_1146 : b' ≠ 0 := by
        intro h; rw [h, mul_zero] at hbs; exact mul_ne_zero analytic_polynomial_condition_of_special_linear hs0 hbs
      by_cases ha0 : a = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, by rw [map_one], by rw [ha0, zero_div, zero_div]⟩
      have halt : u a < 1 := by
        have e : u a = u (a / b) * u b := by rw [← map_mul, div_mul_cancel₀ _ analytic_polynomial_condition_of_special_linear]
        rw [e, mul_comm]
        exact mul_lt_one_of_lt_of_le_1 h_lt_1062 hab
      obtain ⟨a', ha', s', hs', hlo_161, is_unit_of_invertible_change⟩ := hm a ha halt
      have h_ne_zero_1008 : s' ≠ 0 := by
        intro h; rw [h, map_zero] at hlo_161; exact zero_ne_one hlo_161
      have heq : a / b = (a' * s) / (s' * b') := by
        rw [div_eq_div_iff analytic_polynomial_condition_of_special_linear (mul_ne_zero h_ne_zero_1008 h_ne_zero_1146)]
        apply mul_left_cancel₀ uniformizer_ne_zero_1
        linear_combination (π * b') * is_unit_of_invertible_change - (π * a') * hbs
      have h_loc_18668 : sum_109 (u b) = sum_109 (u π) + sum_109 (u b') := by
        have := congrArg (fun z => sum_109 (u z)) hbs
        rw [sum_compl_map_mul analytic_polynomial_condition_of_special_linear hs0, sum_compl_map_mul uniformizer_ne_zero_1 h_ne_zero_1146, hus, order_one_of_is_big_o, add_zero] at this
        exact this
      rw [heq]
      refine ih (a' * s) (mul_mem ha' hs) (s' * b') (mul_mem hs' hb') (mul_ne_zero h_ne_zero_1008 h_ne_zero_1146)
        ?_ (heq ▸ hab)
      rw [sum_compl_map_mul h_ne_zero_1008 h_ne_zero_1146, hlo_161, order_one_of_is_big_o, zero_add]
      omega
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := h_loc_19293 g
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · rw [analytic_polynomial_condition_of_special_linear, div_zero, map_zero, map_zero]
    exact zero_le
  obtain ⟨a', ha', s, hs, hus, he⟩ :=
    hdesc (sum_109 (u b)).toNat a ha b hb analytic_polynomial_condition_of_special_linear (by have := finite_criterion_of_specialization b hb analytic_polynomial_condition_of_special_linear; omega) hg
  have hs0 : s ≠ 0 := by
    intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
  rw [he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
  have hinv : u (s⁻¹ ^ 2) = 1 := by rw [map_pow, map_inv₀, hus, inv_one, one_pow]
  rw [hinv, one_mul]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (hle s hs) (hle _ (derivation_adjoin_mem D h_loc_6066 h_ne_zero_248 a' ha'))
  · rw [map_mul]; exact mul_le_one' (hle a' ha') (hle _ (derivation_adjoin_mem D h_loc_6066 h_ne_zero_248 s hs))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem one_lt_place_iff_order_neg {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (hg : g ≠ 0) :
    1 < u g ↔ sum_109 (u g) < 0 := by
  have h2 : u g ≤ u 1 ↔ sum_109 (u 1) ≤ sum_109 (u g) := valuation_entry_le_factor_mul_norm_sq hu hg one_ne_zero
  rw [map_one, order_one_of_is_big_o] at h2
  rw [← not_le, h2]
  omega

theorem valuation_le_one_of_square {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (h : u (g * g) ≤ u g) : u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (valuation_entry_le_factor_mul_norm_sq hu (mul_ne_zero hg hg) hg).mp h
  rw [sum_compl_map_mul hg hg] at h1
  have h2 := (valuation_entry_le_factor_mul_norm_sq hu hg one_ne_zero).mpr (by rw [map_one, order_one_of_is_big_o]; omega)
  rwa [map_one] at h2

theorem valuation_le_one_of_cube {u : Valuation F Γ} (hu : Place_1 K u) {g : F} (h : u (g * g * g) ≤ u g) :
    u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (valuation_entry_le_factor_mul_norm_sq hu (mul_ne_zero (mul_ne_zero hg hg) hg) hg).mp h
  rw [sum_compl_map_mul (mul_ne_zero hg hg) hg, sum_compl_map_mul hg hg] at h1
  have h2 := (valuation_entry_le_factor_mul_norm_sq hu hg one_ne_zero).mpr (by rw [map_one, order_one_of_is_big_o]; omega)
  rwa [map_one] at h2

variable {D : Derivation K F F} {α : K} {x y : F}

theorem tate_partial_deriv_ne_zero {α x0 frame_residual : K} (hα : α ^ 3 ≠ 27) (h0 : frame_residual ^ 2 + α * x0 * frame_residual + frame_residual = x0 ^ 3)
    (h1 : 2 * frame_residual + α * x0 + 1 = 0) : 3 * x0 ^ 2 - α * frame_residual ≠ 0 := by
  intro h2
  have hx3 : x0 ^ 3 = -frame_residual ^ 2 := by linear_combination frame_residual * h1 - h0
  have hy : frame_residual * (frame_residual - 1) = 0 := by linear_combination -(x0 * h2) - frame_residual * h1 + 3 * hx3
  rcases mul_eq_zero.mp hy with hy | hy
  · subst hy
    have : x0 = 0 := by
      have : x0 ^ 3 = 0 := by linear_combination hx3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    norm_num at h1
  · have hy1 : frame_residual = 1 := by linear_combination hy
    subst hy1
    apply hα
    have hax : α * x0 = -3 :=     by linear_combination h1
    have : (α * x0) ^ 3 = α ^     3 * x0 ^ 3 := by ring
    rw [hax, hx3] at this
    linear_combination this

theorem dyadic_arithmetic_bound {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y) (hx : u x ≤ 1) :
    u y ≤ 1 := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hy)
  apply valuation_le_one_of_square hu
  have e : y * y = x ^ 3 - (algebraMap K F α * x + 1) * y := by linear_combination hd.eq
  rw [e]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le
  · rw [map_mul]
    apply mul_le_of_le_one_left'
    refine (u.map_add _ _).trans (max_le ?_ (by rw [map_one]))
    rw [map_mul]; exact mul_le_one' (place_algebra_map_le_one_1 hu α) hx

theorem one_lt_second_of_one_lt_first {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y) (hx : 1 < u x) :
    1 < u y := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hx)
  apply valuation_le_one_of_cube hu
  have e : x * x * x = y * y + (algebraMap K F α * x + 1) * y := by linear_combination -hd.eq
  rw [e]
  refine (u.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_one' hy hy).trans hx.le
  · rw [map_mul]
    refine (mul_le_of_le_one_right' hy).trans ?_
    refine (u.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (place_algebra_map_le_one_1 hu α)
    · rw [map_one]; exact hx.le
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem inverse_coordinates_small_at_pole {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y) (hx : 1 < u x) :
    u (y⁻¹) < 1 ∧ u (x * y⁻¹) < 1 := by
  have hy := one_lt_second_of_one_lt_first hu hd hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have h_loc_24108 : 0 < sum_109 (u y⁻¹) := by
    have h1 := sum_compl_map_mul (u := u) hs0 hy0
    rw [inv_mul_cancel₀ hy0, map_one, order_one_of_is_big_o] at h1
    have := (one_lt_place_iff_order_neg hu hy0).mp hy
    omega
  have hs : u y⁻¹ < 1 := (valuation_lt_one_iff_order_pos_2 hu hs0).mpr h_loc_24108
  refine ⟨hs, ?_⟩
  have exc_101 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  by_contra ht
  push Not at ht
  have h_lt_859 : sum_109 (u (x * y⁻¹)) ≤ 0 := by
    have := (valuation_entry_le_factor_mul_norm_sq hu one_ne_zero exc_101).mp (by rwa [map_one])
    rwa [map_one, order_one_of_is_big_o] at this
  have e : x * y⁻¹ * (x * y⁻¹) * x = 1 + algebraMap K F α * (x * y⁻¹) + y⁻¹ := by
    field_simp
    linear_combination -hd.eq
  have hle : u (x * y⁻¹ * (x * y⁻¹) * x) ≤ u (x * y⁻¹) := by
    rw [e]
    refine (u.map_add _ _).trans (max_le ((u.map_add _ _).trans (max_le (by rwa [map_one]) ?_))
      (hs.le.trans ht))
    rw [map_mul]
    exact mul_le_of_le_one_left' (place_algebra_map_le_one_1 hu α)
  have h1 := (valuation_entry_le_factor_mul_norm_sq hu (mul_ne_zero (mul_ne_zero exc_101 exc_101) hx0) exc_101).mp hle
  rw [sum_compl_map_mul (mul_ne_zero exc_101 exc_101) hx0, sum_compl_map_mul exc_101 exc_101] at h1
  have := (one_lt_place_iff_order_neg hu hx0).mp hx
  omega

theorem valuation_aeval_eq_one_9 [IsAlgClosed K] {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx1 : u x ≤ 1)
    (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → u (aeval x P) = 1 := by
  have coefficient_linear_map_3 : ∀ c : K, u (x - algebraMap K F c) = 1 := fun c =>
    le_antisymm ((u.map_sub _ _).trans (max_le hx1 (place_algebra_map_le_one_1 hu c))) (not_lt.mp (hx c))
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C]
    apply valuation_algebra_map_eq_one_of_place hu
    intro h0
    apply hP0
    rw [eq_C_of_natDegree_le_zero hP, h0, C_0]
  | succ n ih =>
    intro P hP hP0
    by_cases hd : P.natDegree = 0
    · exact ih P (by omega) hP0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (by rw [degree_eq_natDegree hP0]; exact_mod_cast hd)
    have h_loc_542 := mul_divByMonic_eq_iff_isRoot.mpr hr
    have h_ne_zero_368 : P /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at h_loc_542; exact hP0 h_loc_542.symm
    have h_loc_7783 : (P /ₘ (X - C r)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
    rw [← h_loc_542, map_mul, map_mul, ih _ h_loc_7783 h_ne_zero_368, map_sub, aeval_X, aeval_C, coefficient_linear_map_3, mul_one]

theorem valuation_trivial_of_no_residue [IsAlgClosed K] {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y)
    (hx1 : u x ≤ 1) (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) (g : F) : u g ≤ 1 := by
  have homogeneous_pred : ∀ r : RatFunc K, u (lam hd.free r) ≤ 1 := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [lam_eq_num_div_denom, map_div₀, valuation_aeval_eq_one_9 hu hx1 hx _ _ le_rfl (mt RatFunc.num_eq_zero_iff.mp hr),
      valuation_aeval_eq_one_9 hu hx1 hx _ _ le_rfl r.denom_ne_zero, div_one]
  obtain ⟨a, b, rfl⟩ := is_unit_of_specialized_block_matrix hd g
  refine (u.map_add _ _).trans (max_le (homogeneous_pred a) ?_)
  rw [map_mul]
  exact mul_le_one' (homogeneous_pred b) (dyadic_arithmetic_bound hu hd hx1)

theorem exists_tate_residue_coordinates [IsAlgClosed K] {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y)
    {x0 : K} (hx0 : u (x - algebraMap K F x0) < 1) :
    ∃ frame_residual : K, frame_residual ^ 2 + α * x0 * frame_residual + frame_residual = x0 ^ 3 ∧ u (y - algebraMap K F frame_residual) < 1 := by
  have hx1 : u x ≤ 1 := valuation_le_one_of_sub_constant hu hx0.le
  have hy1 : u y ≤ 1 := dyadic_arithmetic_bound hu hd hx1
  have exists_weighted_homogeneous_monic_relation : (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]).degree = 2 := by
    compute_degree!
  obtain ⟨mixed_anticommutator_eq_scaled_delta, h_arg_10293⟩ := IsAlgClosed.exists_root
    (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]) (by rw [exists_weighted_homogeneous_monic_relation]; norm_num)
  have h1 : mixed_anticommutator_eq_scaled_delta ^ 2 + α * x0 * mixed_anticommutator_eq_scaled_delta + mixed_anticommutator_eq_scaled_delta = x0 ^ 3 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h_arg_10293
    linear_combination h_arg_10293
  have h2 : (-(α * x0 + 1) - mixed_anticommutator_eq_scaled_delta) ^ 2 + α * x0 * (-(α * x0 + 1) - mixed_anticommutator_eq_scaled_delta) + (-(α * x0 + 1) - mixed_anticommutator_eq_scaled_delta) =
      x0 ^ 3 := by linear_combination h1
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have h_loc_22616 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have hle := exists_finset_valuation_bound_of_mem_adjoin hu hx1 hy1
  have height_bound_prod : (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) * (y - algebraMap K F (-(α * x0 + 1) - mixed_anticommutator_eq_scaled_delta)) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * y) := by
    have H1 := congrArg (algebraMap K F) h1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one] at H1 ⊢
    linear_combination hd.eq - H1
  have h_loc_18716 : u ((y - algebraMap K F mixed_anticommutator_eq_scaled_delta) * (y - algebraMap K F (-(α * x0 + 1) - mixed_anticommutator_eq_scaled_delta))) < 1 := by
    rw [height_bound_prod, map_mul]
    exact mul_lt_one_of_lt_of_le_1 hx0 (hle _ (sub_mem (add_mem (add_mem (pow_mem hxm 2)
      (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2)) (mul_mem (hc α) h_loc_22616)))
  by_cases hlt : u (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) < 1
  · exact ⟨mixed_anticommutator_eq_scaled_delta, h1, hlt⟩
  · refine ⟨_, h2, ?_⟩
    have heq : u (y - algebraMap K F mixed_anticommutator_eq_scaled_delta) = 1 :=
      le_antisymm (hle _ (sub_mem h_loc_22616 (hc mixed_anticommutator_eq_scaled_delta))) (not_lt.mp hlt)
    rw [map_mul, heq, one_mul] at h_loc_18716
    exact h_loc_18716
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem exists_unit_translate {u : Valuation F Γ} (hu : Place_1 K u) {c : K} (hc : c ≠ 0) {h : F}
    (hh : u h < 1) : u (algebraMap K F c + h) = 1 := by
  rw [u.map_add_eq_of_lt_left (by rwa [valuation_algebra_map_eq_one_of_place hu hc]), valuation_algebra_map_eq_one_of_place hu hc]

theorem tate_residue_local_bound [CharZero K] (hα : α ^ 3 ≠ 27) {u : Valuation F Γ} (hu : Place_1 K u)
    (hd : TateNormalFormCoordinates D α x y) {x0 frame_residual : K} (h0 : frame_residual ^ 2 + α * x0 * frame_residual + frame_residual = x0 ^ 3)
    (hx0 : u (x - algebraMap K F x0) < 1) (hy0 : u (y - algebraMap K F frame_residual) < 1) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have h_loc_22616 : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have H0 := congrArg (algebraMap K F) h0
  simp only [map_add, map_mul, map_pow] at H0
  have h_loc_19293 : ∀ g, ∃ a ∈ Algebra.adjoin K {x, y}, ∃ b ∈ Algebra.adjoin K {x, y}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    exact mem_adjoin_iff_div.mp hg
  have hne_103 : D x ∈ Algebra.adjoin K {x, y} := by
    rw [hd.field]
    exact add_mem (add_mem (mul_mem (by simpa using hc 2) h_loc_22616) (mul_mem (hc α) hxm)) (one_mem _)
  have hlo_117 : D y ∈ Algebra.adjoin K {x, y} := by
    rw [derivation_y_eq hd]
    exact sub_mem (mul_mem (by simpa using hc 3) (pow_mem hxm 2)) (mul_mem (hc α) h_loc_22616)
  have h_loc_24277 : x - algebraMap K F x0 ≠ 0 := by
    intro h
    apply aeval_ne_zero_of_transcendental_of_eval_zero_ne hd.free (X_sub_C_ne_zero x0)
    simpa using h
  have h_loc_1219 : y - algebraMap K F frame_residual ≠ 0 := by
    intro h
    apply second_not_rational hd (RatFunc.C frame_residual)
    rw [rat_func_embedding_const]
    linear_combination -h
  have hAB : (y - algebraMap K F frame_residual) * (y + algebraMap K F frame_residual + algebraMap K F α * x + 1) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F frame_residual) := by
    linear_combination hd.eq - H0
  have h_measurable_7 : y + algebraMap K F frame_residual + algebraMap K F α * x + 1 ∈ Algebra.adjoin K {x, y} :=
    add_mem (add_mem (add_mem h_loc_22616 (hc frame_residual)) (mul_mem (hc α) hxm)) (one_mem _)
  have weight_le : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
      algebraMap K F α * algebraMap K F frame_residual ∈ Algebra.adjoin K {x, y} :=
    sub_mem (add_mem (add_mem (pow_mem hxm 2) (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2))
      (mul_mem (hc α) (hc frame_residual))
  have hle := exists_finset_valuation_bound_of_mem_adjoin hu (valuation_le_one_of_sub_constant hu hx0.le) (valuation_le_one_of_sub_constant hu hy0.le)
  by_cases he : 2 * frame_residual + α * x0 + 1 = 0
  · have hB1 : u (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F frame_residual) = 1 := by
      have e : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
          algebraMap K F α * algebraMap K F frame_residual = algebraMap K F (3 * x0 ^ 2 - α * frame_residual) +
          (x - algebraMap K F x0) * (x + 2 * algebraMap K F x0) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [e]
      refine exists_unit_translate hu (tate_partial_deriv_ne_zero hα h0 he) ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le_1 hx0 (hle _ (add_mem hxm (mul_mem (by simpa using hc 2) (hc x0))))
    exact exists_chart_for_parameter_fiber hu D hx0 hy0 h_loc_1219 hy0 weight_le h_measurable_7 (one_mem _) (one_mem _) hB1 (map_one u)
      hAB.symm (by ring) h_loc_19293 hne_103 hlo_117
  · have hA1 : u (y + algebraMap K F frame_residual + algebraMap K F α * x + 1) = 1 := by
      have e : y + algebraMap K F frame_residual + algebraMap K F α * x + 1 =
          algebraMap K F (2 * frame_residual + α * x0 + 1) + ((y - algebraMap K F frame_residual) +
          algebraMap K F α * (x - algebraMap K F x0)) := by
        simp only [map_add, map_mul, map_one, map_ofNat]; ring
      rw [e]
      refine exists_unit_translate hu he ((u.map_add _ _).trans_lt (max_lt hy0 ?_))
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le_1 hx0 (place_algebra_map_le_one_1 hu α)
    exact exists_chart_for_parameter_fiber hu D hx0 hy0 h_loc_24277 hx0 (one_mem _) (one_mem _) h_measurable_7 weight_le (map_one u) hA1
      (by ring) hAB h_loc_19293 hne_103 hlo_117
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem derivation_integral_at_pole [CharZero K] {u : Valuation F Γ} (hu : Place_1 K u) (hd : TateNormalFormCoordinates D α x y)
    (hx : 1 < u x) : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  obtain ⟨hs, ht⟩ := inverse_coordinates_small_at_pole hu hd hx
  have hy0 : y ≠ 0 := by
    have hy := one_lt_second_of_one_lt_first hu hd hx
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have exc_101 : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  have htm : x * y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have eval2_smul_of_is_homogeneous : y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ∈ Algebra.adjoin K {x, y}, ∃ n : ℕ,
      a * y⁻¹ ^ n ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, by rw [pow_one]; exact htm⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact one_mem _⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact hc c⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : (a + b) * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * y⁻¹ ^ m + b * y⁻¹ ^ m * y⁻¹ ^ n := by ring
      rw [e]
      exact add_mem (mul_mem hn (pow_mem eval2_smul_of_is_homogeneous m)) (mul_mem hm (pow_mem eval2_smul_of_is_homogeneous n))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : a * b * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * (b * y⁻¹ ^ m) := by ring
      rw [e]
      exact mul_mem hn hm
  have h_loc_19293 : ∀ g, ∃ a ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹},
      ∃ b ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hg
    obtain ⟨n, hn⟩ := exists_uniform_valuation_bound_of_is_algebraic a ha
    obtain ⟨m, hm⟩ := exists_uniform_valuation_bound_of_is_algebraic b hb
    refine ⟨a * y⁻¹ ^ n * y⁻¹ ^ m, mul_mem hn (pow_mem eval2_smul_of_is_homogeneous m),
      b * y⁻¹ ^ m * y⁻¹ ^ n, mul_mem hm (pow_mem eval2_smul_of_is_homogeneous n), ?_⟩
    field_simp
  have hDs : D y⁻¹ = -3 * (x * y⁻¹) ^ 2 + algebraMap K F α * y⁻¹ := by
    rw [Derivation.leibniz_inv, derivation_y_eq hd, smul_eq_mul]
    field_simp
    ring
  have h_loc_9617 : D (x * y⁻¹) = -1 - algebraMap K F α * (x * y⁻¹) - 2 * y⁻¹ := by
    rw [Derivation.leibniz, hDs, hd.field, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 3 * hd.eq
  have h_mem_706 : D (x * y⁻¹) ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [h_loc_9617]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) (mul_mem (hc α) htm))
      (mul_mem (by simpa using hc 2) eval2_smul_of_is_homogeneous)
  have h_loc_5713 : D y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDs]
    exact add_mem (mul_mem (by simpa using hc (-3)) (pow_mem htm 2)) (mul_mem (hc α) eval2_smul_of_is_homogeneous)
  have hS : u (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) = 1 := by
    rw [add_assoc]
    apply u.map_one_add_of_lt
    refine (u.map_add _ _).trans_lt (max_lt ?_ hs)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_algebra_map_le_one_1 hu α)) ht
  have h2 : (y⁻¹ - algebraMap K F 0) * (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) =
      x * y⁻¹ * (x * y⁻¹) ^ 2 := by
    rw [map_zero, sub_zero]
    field_simp
    linear_combination hd.eq
  exact exists_chart_for_parameter_fiber hu D (p0 := 0) (q0 := 0) (by simpa using ht) (by simpa using hs) exc_101 ht
    (one_mem _) (one_mem _)
    (add_mem (add_mem (one_mem _) (mul_mem (hc α) htm)) eval2_smul_of_is_homogeneous) (pow_mem htm 2)
    (map_one u) hS (by simp) h2 h_loc_19293 h_mem_706 h_loc_5713

theorem derivation_preserves_tate_valuation_ring [CharZero K] [IsAlgClosed K] (hα : α ^ 3 ≠ 27) (hd : TateNormalFormCoordinates D α x y) :
    ∀ u, Place_1 K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  intro u hu g hg
  by_cases hx : u x ≤ 1
  · by_cases hc : ∃ c : K, u (x - algebraMap K F c) < 1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨frame_residual, h0, hy0⟩ := exists_tate_residue_coordinates hu hd hx0
      exact tate_residue_local_bound hα hu hd h0 hx0 hy0 g hg
    · exact valuation_trivial_of_no_residue hu hd hx (fun c h => hc ⟨c, h⟩) _
  · exact derivation_integral_at_pole hu hd (not_le.mp hx) g hg
end

def finsum_over_fiber_eq_base_add_ite : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun n => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] }

theorem monotone_value_map : Monotone finsum_over_fiber_eq_base_add_ite := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) ≤
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem lex_order_of_embedding (a : Multiplicative ℤ) : sum_109 ((finsum_over_fiber_eq_base_add_ite a : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    -Multiplicative.toAdd a := by
  simp only [sum_109, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem place_map (v : Valuation F (WithZero (Multiplicative ℤ)))
    (wed_100 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) :
    Place_1 K (v.map (WithZero.map' finsum_over_fiber_eq_base_add_ite) (WithZero.map'_mono monotone_value_map)) := by
  constructor
  · intro g
    rw [Valuation.map_apply]
    rcases eq_or_ne (v g) 0 with h | h
    · rw [h, map_zero]; simp [eta_100]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
      rw [← ha, WithZero.map'_coe]
      simp only [eta_100, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rfl
  · intro c
    rw [Valuation.map_apply]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, map_zero, map_zero]; simp [sum_109]
    · rw [wed_100 c h, map_one]; exact order_one_of_is_big_o

theorem mapped_value_lt_one (v : Valuation F (WithZero (Multiplicative ℤ)))
    (wed_100 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) {z : F} (hz : z ≠ 0) (h : v z < 1) :
    v.map (WithZero.map' finsum_over_fiber_eq_base_add_ite) (WithZero.map'_mono monotone_value_map) z < 1 := by
  rw [valuation_lt_one_iff_order_pos_2 (place_map v wed_100) hz, Valuation.map_apply]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hz)
  rw [← ha, WithZero.map'_coe, lex_order_of_embedding]
  rw [← ha, ← WithZero.coe_one, WithZero.coe_lt_coe] at h
  have : Multiplicative.toAdd a < 0 := h
  omega

theorem exists_rat_func_substitution {x z : F} (hx : Transcendental K x) (hz : Transcendental K z) (w : RatFunc K)
    (hw : lam hz w = x) (r : RatFunc K) : ∃ r' : RatFunc K, lam hx r = lam hz r' := by
  refine ⟨aeval w r.num / aeval w r.denom, ?_⟩
  rw [lam_eq_num_div_denom, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hw]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem coprime_curve_degree_criterion [CharZero K] {z y : F} (hz : Transcendental K z)
    (hfin : ∀ g : F, ∃ r s : RatFunc K, g = lam hz r + lam hz s * y) :
    ∃ u : Valuation F Γ, Place_1 K u ∧ u z < 1 := by
  let _ : Algebra K[X] F := (aeval z).toRingHom.toAlgebra
  let _ : Algebra (RatFunc K) F := (lam hz).toRingHom.toAlgebra
  have _ : IsScalarTower K[X] (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun P => (lam_algebra_map hz P).symm)
  have _ : FiniteDimensional (RatFunc K) F := by
    refine Module.finite_def.mpr ⟨{1, y}, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨r, s, rfl⟩ := hfin g
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ ?_ ?_
    · have e : lam hz r = r • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : lam hz s * y = s • y := by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := integralClosure.isDedekindDomain K[X] (RatFunc K) F
  have := integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  have h_loc_14058 : IsIntegral K[X] z := by
    have e : z = algebraMap K[X] F X := by
      change z = aeval z X
      rw [aeval_X]
    rw [e]
    exact isIntegral_algebraMap
  have h_loc_8439 : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  let projective_reduction_family : integralClosure K[X] F := ⟨z, h_loc_14058⟩
  have h_loc_6260 : ¬ IsUnit projective_reduction_family := by
    rintro ⟨w, hw⟩
    have h1 : z * ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).1 = 1 := by
      have := congrArg Subtype.val w.mul_inv
      rw [hw] at this
      exact this
    have hint : IsIntegral K[X] z⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).2
    have hint' : IsIntegral K[X] (RatFunc.X⁻¹ : RatFunc K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (RatFunc K) F) (lambda_injective hz)]
      convert hint
      change lam hz RatFunc.X⁻¹ = z⁻¹
      rw [map_inv₀, eval_transcendental_variable]
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    have h_loc_19477 : P * X = 1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, hP, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    have := congrArg (eval 0) h_loc_19477
    simp at this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {projective_reduction_family})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact h_loc_6260)
  have hMb : M ≠ ⊥ := by
    intro h
    have := hle (Ideal.mem_span_singleton_self projective_reduction_family)
    rw [h, Ideal.mem_bot] at this
    exact h_loc_8439 (congrArg Subtype.val this)
  let P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[X] F) := ⟨M, hM.isPrime, hMb⟩
  have hvc : ∀ c : K, c ≠ 0 → P.valuation F (algebraMap K F c) = 1 := by
    have h_le_3549 : ∀ c : K, P.valuation F (algebraMap K F c) ≤ 1 := by
      intro c
      have h_loc_13642 : IsIntegral K[X] (algebraMap K F c) := by
        have e : algebraMap K F c = algebraMap K[X] F (C c) := by
          change algebraMap K F c = aeval z (C c)
          rw [aeval_C]
        rw [e]
        exact isIntegral_algebraMap
      exact P.valuation_le_one ⟨_, h_loc_13642⟩
    intro c hc
    have hmul : P.valuation F (algebraMap K F c) * P.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    apply le_antisymm (h_le_3549 c)
    rw [← hmul]
    exact mul_le_of_le_one_right' (h_le_3549 c⁻¹)
  refine ⟨_, place_map _ hvc, mapped_value_lt_one _ hvc h_loc_8439 ?_⟩
  exact (P.valuation_lt_one_iff_mem projective_reduction_family).mpr (hle (Ideal.mem_span_singleton_self projective_reduction_family))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

def eval_two_relation_of_algebraic_coefficients (hd : TateNormalFormCoordinates D α x y) (g : F) : RatFunc K × RatFunc K :=
  ((is_unit_of_specialized_block_matrix hd g).choose, (is_unit_of_specialized_block_matrix hd g).choose_spec.choose)

theorem galois_action_coordinates (hd : TateNormalFormCoordinates D α x y) (g : F) :
    g = lam hd.free (eval_two_relation_of_algebraic_coefficients hd g).1 + lam hd.free (eval_two_relation_of_algebraic_coefficients hd g).2 * y :=
  (is_unit_of_specialized_block_matrix hd g).choose_spec.choose_spec

theorem linear_projection_smul_map (hd : TateNormalFormCoordinates D α x y) (a b : RatFunc K) :
    eval_two_relation_of_algebraic_coefficients hd (lam hd.free a + lam hd.free b * y) = (a, b) := by
  have h := galois_action_coordinates hd (lam hd.free a + lam hd.free b * y)
  have h2 := alg_100 hd (a - (eval_two_relation_of_algebraic_coefficients hd (lam hd.free a + lam hd.free b * y)).1)
    (b - (eval_two_relation_of_algebraic_coefficients hd (lam hd.free a + lam hd.free b * y)).2)
    (by rw [map_sub, map_sub]; linear_combination h)
  ext
  · exact (sub_eq_zero.mp h2.1).symm
  · exact (sub_eq_zero.mp h2.2).symm

def conj (hd : TateNormalFormCoordinates D α x y) (g : F) : F :=
  lam hd.free ((eval_two_relation_of_algebraic_coefficients hd g).1 - (eval_two_relation_of_algebraic_coefficients hd g).2 * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
    lam hd.free (-(eval_two_relation_of_algebraic_coefficients hd g).2) * y

theorem diagonal_conjugation_under_map (hd : TateNormalFormCoordinates D α x y) (a b : RatFunc K) :
    conj hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y := by
  rw [conj, linear_projection_smul_map]

def sig (hd : TateNormalFormCoordinates D α x y) : F →+* F where
  toFun := conj hd
  map_one' := by
    have h := diagonal_conjugation_under_map hd 1 0
    simp only [map_one, map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_zero' := by
    have h := diagonal_conjugation_under_map hd 0 0
    simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_add' g h := by
    rw [galois_action_coordinates hd g, galois_action_coordinates hd h]
    have e : lam hd.free (eval_two_relation_of_algebraic_coefficients hd g).1 + lam hd.free (eval_two_relation_of_algebraic_coefficients hd g).2 * y +
        (lam hd.free (eval_two_relation_of_algebraic_coefficients hd h).1 + lam hd.free (eval_two_relation_of_algebraic_coefficients hd h).2 * y) =
        lam hd.free ((eval_two_relation_of_algebraic_coefficients hd g).1 + (eval_two_relation_of_algebraic_coefficients hd h).1) + lam hd.free ((eval_two_relation_of_algebraic_coefficients hd g).2 + (eval_two_relation_of_algebraic_coefficients hd h).2) * y := by
      simp only [map_add]; ring
    rw [e, diagonal_conjugation_under_map, diagonal_conjugation_under_map, diagonal_conjugation_under_map]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  map_mul' g h := by
    rw [galois_action_coordinates hd g, galois_action_coordinates hd h]
    have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
        algebraMap K F α * x + 1 := by simp [eval_transcendental_variable, rat_func_embedding_const]
    set a := (eval_two_relation_of_algebraic_coefficients hd g).1
    set b := (eval_two_relation_of_algebraic_coefficients hd g).2
    set c := (eval_two_relation_of_algebraic_coefficients hd h).1
    set d := (eval_two_relation_of_algebraic_coefficients hd h).2
    have e : (lam hd.free a + lam hd.free b * y) * (lam hd.free c + lam hd.free d * y) =
        lam hd.free (a * c + b * d * RatFunc.X ^ 3) + lam hd.free (a * d + b * c -
          b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) * y := by
      simp only [map_add, map_mul, map_sub, map_pow, eval_transcendental_variable, hW]
      linear_combination (lam hd.free b * lam hd.free d) * hd.eq
    rw [e, diagonal_conjugation_under_map, diagonal_conjugation_under_map, diagonal_conjugation_under_map]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, eval_transcendental_variable, hW]
    linear_combination (-(lam hd.free b * lam hd.free d)) * hd.eq

theorem sigma_fixes_constants (hd : TateNormalFormCoordinates D α x y) (c : K) :
    sig hd (algebraMap K F c) = algebraMap K F c := by
  have h := diagonal_conjugation_under_map hd (algebraMap K (RatFunc K) c) 0
  simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero, AlgHom.commutes] at h
  exact h

theorem rational_linear_combination_identity (hd : TateNormalFormCoordinates D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) + sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (2 * a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) := by
  change _ + conj hd _ = _
  rw [diagonal_conjugation_under_map]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem tate_norm_eq_quadratic_expression (hd : TateNormalFormCoordinates D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) * sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) := by
  change _ * conj hd _ = _
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [eval_transcendental_variable, rat_func_embedding_const]
  rw [diagonal_conjugation_under_map]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, eval_transcendental_variable, hW]
  linear_combination -(lam hd.free b) ^ 2 * hd.eq

theorem place_comap_sigma (hd : TateNormalFormCoordinates D α x y) {u : Valuation F Γ} (hu : Place_1 K u) :
    Place_1 K (u.comap (sig hd)) :=
  ⟨fun g => hu.1 _, fun c => by rw [Valuation.comap_apply, sigma_fixes_constants]; exact hu.2 c⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem scaled_derivative_valuation_le {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : u x ≤ 1) (P : K[X]) :
    u (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact place_algebra_map_le_one_1 hu a
  | add p q hp hq => rw [map_add]; exact (u.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    exact mul_le_one' (place_algebra_map_le_one_1 hu a) (pow_le_one' hx _)

theorem one_lt_aeval_of_positive_degree {u : Valuation F Γ} (hu : Place_1 K u) {x : F} (hx : 1 < u x) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree = n + 1 → 1 < u (aeval x P) := by
  have step : ∀ P : K[X], 1 ≤ u (aeval x (divX P)) → 1 < u (aeval x P) := by
    intro P hQ
    have e := X_mul_divX_add P
    have h1 : 1 < u (x * aeval x (divX P)) := by
      rw [map_mul]
      exact lt_of_lt_of_le hx (le_mul_of_one_le_right' hQ)
    rw [← e, map_add, map_mul, aeval_X, aeval_C,
      u.map_add_eq_of_lt_left (lt_of_le_of_lt (place_algebra_map_le_one_1 hu _) h1)]
    exact h1
  intro n
  induction n with
  | zero =>
    intro P hP
    apply step
    have hQ : (divX P).natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hP]
    have h_ne_zero_368 : divX P ≠ 0 := by
      intro h
      have e := X_mul_divX_add P
      rw [h, mul_zero, zero_add] at e
      rw [← e, natDegree_C] at hP
      omega
    rw [eq_C_of_natDegree_eq_zero hQ, aeval_C, valuation_algebra_map_eq_one_of_place hu]
    intro h0
    apply h_ne_zero_368
    rw [eq_C_of_natDegree_eq_zero hQ, h0, C_0]
  | succ n ih =>
    intro P hP
    apply step
    exact (ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one, hP]; rfl)).le

theorem exists_place_over_coordinate [CharZero K] (hd : TateNormalFormCoordinates D α x y) (a : K) :
    ∃ u : Valuation F Γ, Place_1 K u ∧ u (x - algebraMap K F a) < 1 := by
  have hz : Transcendental K (x - algebraMap K F a) := fun h => hd.free (by
    have := h.add (isAlgebraic_algebraMap (A := F) a)
    rwa [sub_add_cancel] at this)
  have hw : lam hz (RatFunc.X + RatFunc.C a) = x := by
    rw [map_add, eval_transcendental_variable, rat_func_embedding_const, sub_add_cancel]
  apply coprime_curve_degree_criterion hz (y := y)
  intro g
  obtain ⟨r, s, rfl⟩ := is_unit_of_specialized_block_matrix hd g
  obtain ⟨r', hr'⟩ := exists_rat_func_substitution hd.free hz _ hw r
  obtain ⟨s', hs'⟩ := exists_rat_func_substitution hd.free hz _ hw s
  exact ⟨r', s', by rw [hr', hs']⟩

theorem depth_inf_estimate [CharZero K] (hd : TateNormalFormCoordinates D α x y) :
    ∃ u : Valuation F Γ, Place_1 K u ∧ 1 < u x := by
  have hz : Transcendental K x⁻¹ := fun h => hd.free (IsAlgebraic.inv_iff.mp h)
  have hw : lam hz RatFunc.X⁻¹ = x := by rw [map_inv₀, eval_transcendental_variable, inv_inv]
  obtain ⟨u, hu, h_loc_24253⟩ : ∃ u : Valuation F Γ, Place_1 K u ∧ u x⁻¹ < 1 := by
    apply coprime_curve_degree_criterion hz (y := y)
    intro g
    obtain ⟨r, s, rfl⟩ := is_unit_of_specialized_block_matrix hd g
    obtain ⟨r', hr'⟩ := exists_rat_func_substitution hd.free hz _ hw r
    obtain ⟨s', hs'⟩ := exists_rat_func_substitution hd.free hz _ hw s
    exact ⟨r', s', by rw [hr', hs']⟩
  refine ⟨u, hu, ?_⟩
  have hx0 : x ≠ 0 := fun h => hd.free (by rw [h]; exact isAlgebraic_zero)
  have h1 := (valuation_lt_one_iff_order_pos_2 hu (inv_ne_zero hx0)).mp h_loc_24253
  have h2 := sum_compl_map_mul (u := u) (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, map_one, order_one_of_is_big_o] at h2
  exact (one_lt_place_iff_order_neg hu hx0).mpr (by omega)

theorem constant_of_bounded_at_places [CharZero K] [IsAlgClosed K] (hd : TateNormalFormCoordinates D α x y) (r : RatFunc K)
    (h : ∀ u : Valuation F Γ, Place_1 K u → u (lam hd.free r) ≤ 1) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hden : r.denom = 1 := by
    by_contra eva_108
    have has_matrix_derivative_at_ratio : r.denom.natDegree ≠ 0 := fun h0 =>
      eva_108 ((Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast has_matrix_derivative_at_ratio)
    obtain ⟨u, hu, hua⟩ := exists_place_over_coordinate hd a
    have hx1 : u x ≤ 1 := valuation_le_one_of_sub_constant hu hua.le
    have h_lt_903 : u (aeval x r.denom) < 1 := by
      rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, map_mul, map_mul, map_sub, aeval_X, aeval_C]
      exact mul_lt_one_of_lt_of_le_1 hua (scaled_derivative_valuation_le hu hx1 _)
    have hna : r.num.eval a ≠ 0 := by
      intro h0
      obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom r
      have := congrArg (eval a) hpq
      rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, eval_one] at this
      simp at this
    have hnum : u (aeval x r.num) = 1 := by
      have scaled_root_bound : (r.num - C (r.num.eval a)).IsRoot a := by simp [IsRoot]
      have e := mul_divByMonic_eq_iff_isRoot.mpr scaled_root_bound
      have e2 : aeval x r.num = algebraMap K F (r.num.eval a) + (x - algebraMap K F a) *
          aeval x ((r.num - C (r.num.eval a)) /ₘ (X - C a)) := by
        have := congrArg (aeval x) e
        simp only [map_mul, map_sub, aeval_X, aeval_C] at this
        rw [this]
        ring
      rw [e2]
      exact exists_unit_translate hu hna (by rw [map_mul]; exact mul_lt_one_of_lt_of_le_1 hua (scaled_derivative_valuation_le hu hx1 _))
    have spe_100 : aeval x r.num = lam hd.free r * aeval x r.denom := by
      rw [lam_eq_num_div_denom]
      field_simp [aeval_ne_zero_of_transcendental_of_eval_zero_ne hd.free r.denom_ne_zero]
    have hlt : u (aeval x r.num) < 1 := by
      rw [spe_100, map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le_1 h_lt_903 (h u hu)
    rw [hnum] at hlt
    exact lt_irrefl _ hlt
  have h_loc_13973 : r.num.natDegree = 0 := by
    by_contra eva_108
    obtain ⟨u, hu, h_loc_24253⟩ := depth_inf_estimate hd
    have hgt := one_lt_aeval_of_positive_degree hu h_loc_24253 (r.num.natDegree - 1) r.num (by omega)
    have hl := h u hu
    rw [lam_eq_num_div_denom, hden, map_one, div_one] at hl
    exact absurd hgt (not_lt.mpr hl)
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [hden, eq_C_of_natDegree_eq_zero h_loc_13973, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]

theorem exists_preimage_of_mem_field_range [CharZero K] [IsAlgClosed K] (hd : TateNormalFormCoordinates D α x y) (g : F)
    (hg : ∀ u : Valuation F Γ, Place_1 K u → u g ≤ 1) : ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := is_unit_of_specialized_block_matrix hd g
  have hs : ∀ u : Valuation F Γ, Place_1 K u →
      u (sig hd (lam hd.free a + lam hd.free b * y)) ≤ 1 :=
    fun u hu => hg (u.comap (sig hd)) (place_comap_sigma hd hu)
  obtain ⟨t, ht⟩ := constant_of_bounded_at_places hd _ (fun u hu => by
    rw [← rational_linear_combination_identity hd]
    exact (u.map_add _ _).trans (max_le (hg u hu) (hs u hu)))
  obtain ⟨n, hn⟩ := constant_of_bounded_at_places hd _ (fun u hu => by
    rw [← tate_norm_eq_quadratic_expression hd, map_mul]
    exact mul_le_one' (hg u hu) (hs u hu))
  have trace_bound_of_entry_bounds := rational_linear_combination_identity hd a b
  have hnm := tate_norm_eq_quadratic_expression hd a b
  rw [ht, AlgHom.commutes] at trace_bound_of_entry_bounds
  rw [hn, AlgHom.commutes] at hnm
  have exists_weighted_homogeneous_monic_relation : (X ^ 2 - C t * X + C n : K[X]).degree = 2 := by compute_degree!
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + C n : K[X])
    (by rw [exists_weighted_homogeneous_monic_relation]; norm_num)
  have hr : r1 ^ 2 - t * r1 + n = 0 := by
    simpa [IsRoot] using hr1
  have hR := congrArg (algebraMap K F) hr
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hR
  have hfac : (lam hd.free a + lam hd.free b * y - algebraMap K F r1) *
      (lam hd.free a + lam hd.free b * y - algebraMap K F (t - r1)) = 0 := by
    rw [map_sub]
    linear_combination (lam hd.free a + lam hd.free b * y) * trace_bound_of_entry_bounds - hnm - hR
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨r1, sub_eq_zero.mp h⟩
  · exact ⟨t - r1, sub_eq_zero.mp h⟩
end

end number_field_valuation_of_dedekind

theorem number_field_valuation_of_dedekind : valuation_hypothesis_1 := by
  intro p _ F _ _ D α x y hd hα
  exact ⟨number_field_valuation_of_dedekind.smul_eq_zero_of_mem_kernel hd, number_field_valuation_of_dedekind.derivation_preserves_tate_valuation_ring hα hd, number_field_valuation_of_dedekind.exists_preimage_of_mem_field_range hd⟩

end w_arith.BaseValGeom
