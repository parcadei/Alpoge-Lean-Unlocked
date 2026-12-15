import P.IsAlgebraicOfPolynomialRelation_M56348

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions GeneratedDegreeBound Std theta_transformation_law_3 mat_110 IsRat pairing_condition_of_abs_det_le exists_positive_trace_ratio period_endomorphism_algebra projective_point_field_condition dist_le_of_rare_residue_error)

@[fun_prop] def weighted_norm_bound (f : ℕ → ℕ) : Prop := ∃ c, ∀ x, f x ≤ (x + 2) ^ c
@[fun_prop] theorem weighted_norm_identity : weighted_norm_bound fun x => x := ⟨1, fun x => by simp⟩
@[fun_prop] theorem const_mem_analytic_space (a : ℕ) : weighted_norm_bound fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
@[fun_prop] theorem normalized_inverse_data_mul {f g : ℕ → ℕ} (a : weighted_norm_bound f) (b : weighted_norm_bound g) : weighted_norm_bound fun x => f x * g x :=
  ⟨_, fun x => (Nat.mul_le_mul (a.choose_spec x) (b.choose_spec x)).trans_eq (pow_add _ _ _).symm⟩
@[fun_prop] theorem weighted_norm_bound_add {f g : ℕ → ℕ} (a : weighted_norm_bound f) (b : weighted_norm_bound g) : weighted_norm_bound fun x => f x + g x := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  refine ⟨m + n + 1, fun x => ?_⟩
  have := (a x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m n))
  have := (b x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left n m))
  rw [pow_succ]
  nlinarith
@[fun_prop] theorem mem_of_pow_mem_3 {f : ℕ → ℕ} (a : weighted_norm_bound f) (n : ℕ) : weighted_norm_bound fun x => f x ^ n :=
  ⟨_, fun x => (Nat.pow_le_pow_left (a.choose_spec x) n).trans_eq (pow_mul _ _ _).symm⟩
@[fun_prop] theorem weighted_norm_comp {f g : ℕ → ℕ} (a : weighted_norm_bound f) (b : weighted_norm_bound g) : weighted_norm_bound fun x => f (g x) :=
  (mem_of_pow_mem_3 (weighted_norm_bound_add b (const_mem_analytic_space 2)) a.choose).imp fun _ h x => (a.choose_spec _).trans (h x)
theorem weighted_norm_bound.logarithmic_size_estimate {f : ℕ → ℕ} (h : weighted_norm_bound f) : ∃ c, ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, h⟩ := h
  refine ⟨2 * c, fun X first_variable_not_mem_ideal => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one first_variable_not_mem_ideal]) c

theorem Bou_100.mono {r : ℕ} {κ R : Type} [Ring R] {v : Matrix κ (Fin r) R} {Y Y' : ℝ} (h : Bou_100 v Y) (le : Y ≤ Y') :
    Bou_100 v Y' := by
  refine fun n hn => (h n hn).imp fun _ h => ⟨h.1, Submodule.span_mono (fun _ hb => ?_) h.2⟩
  exact ⟨fun j => (hb.1 j).trans le, hb.2.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem exists_simultaneous_dirichlet_approximation (p : ι → ℝ) {Q : ℕ} (h : 0 < Q) : ∃ (q : ℕ) (l : ι → ℤ), 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
    ∀ i, |((q : ℝ) • p + mixed_monomial_coordinate l) i| * Q ≤ 1 := by
  have entry_condition : (0 : ℝ) < Q := by exact_mod_cast h
  obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (j : Fin (Q ^ Fintype.card ι + 1)) i =>
    (⟨⌊Int.fract (j * p i) * Q⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) entry_condition.le)).2
      (mul_lt_of_lt_one_left entry_condition (Int.fract_lt_one _))⟩ : Fin Q)) (by simp)
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (by omega)
  refine ⟨b - a, fun i => ⌊a * p i⌋ - ⌊b * p i⌋, by omega, by omega, fun i => ?_⟩
  have e : ⌊Int.fract (a * p i) * Q⌋₊ = ⌊Int.fract (b * p i) * Q⌋₊ := congrArg Fin.val (congrFun e i)
  have h1 := fun x : ℝ => Nat.floor_le (mul_nonneg (Int.fract_nonneg x) entry_condition.le)
  have h2 := fun x : ℝ => Nat.lt_floor_add_one (Int.fract x * Q)
  rw [← abs_of_pos entry_condition, ← abs_mul, show (((b - a : ℕ) : ℝ) • p + mixed_monomial_coordinate fun i => ⌊a * p i⌋ - ⌊b * p i⌋) i =
    Int.fract (b * p i) - Int.fract (a * p i) by
      simp only [mixed_monomial_coordinate, Int.fract, Nat.cast_sub (show (a : ℕ) ≤ b from lt.le), Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
      ring, abs_le]
  constructor <;> linarith [h1 (a * p i), h2 (b * p i), e ▸ h2 (a * p i), e ▸ h1 (a * p i), h1 (b * p i)]

theorem analytic_bound_half_ball {A : Type} [AddCommGroup A] [Module ℚ A] {B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ} (s : ∀ x y, B x y = B y x)
    (p : ∀ x, 0 ≤ B x x) (x y : A) : B x y ^ 2 ≤ B x x * B y y := by
  have := discrim_le_zero (a := B x x) (b := 2 * B x y) (c := B y y) fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
      have := p (q • x + y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, s y x] at this
      linarith
  rw [discrim] at this
  linarith

omit [DecidableEq ι] in
theorem abs_dot_product_le_card_mul {f g : ι → ℝ} {a b : ℝ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) :
    |f ⬝ᵥ g| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hf l) (hg l) (abs_nonneg _) ((abs_nonneg _).trans (hf l)))).trans_eq (by simp))

theorem radical_certificate_le_card_cube (hE : Std E) {X b : ℝ} (blo_104 : ∀ i j, |J i j| ≤ X) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ b) :
    exists_bounded_radical_certificate E J w ≤ Fintype.card ι ^ 3 * X * b ^ 2 :=
  (le_abs_self _).trans ((abs_dot_product_le_card_mul (fun i => abs_dot_product_le_card_mul (blo_104 i) hw) fun i => abs_dot_product_le_card_mul (a := 1)
    (fun j => by rw [map_apply]; exact_mod_cast hE.2 i j) hw).trans_eq (by ring))

theorem mul_add_log_lt_sq {a η : ℕ} : (a : ℝ) * (η + Real.log (((a * (η + 4) + 2) ^ 2 : ℕ) + 1)) < ((a * (η + 4) + 2) ^ 2 : ℕ) := by
  push_cast
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have e0 : (0 : ℝ) ≤ a * η := by positivity
  generalize hS : (a : ℝ) * (η + 4) + 2 = S
  have paired_coordinate_locus_1 : 2 ≤ S := by linarith
  have : Real.log (S ^ 2 + 1) ≤ 2 * S := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * S) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg e0 (sub_nonneg.2 paired_coordinate_locus_1), mul_nonneg a0 (sub_nonneg.2 paired_coordinate_locus_1)]

theorem partial_derivative_relations (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) (n1 : exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : complex_binary_matrix) (nz : number_field_galois_condition_1) (transpose_mul_form_eq_form_mul : height_condition_finitely_generated_subfield) (definable_formula_exists_arrays : weighted_value_condition) (eva_104 : galois_extension_condition_3) (rel : siegel_family_number_field_valuation_condition) : repeated_block_matrix := by
  intro ι _ _ M r number_field_polynomial_data_2 M0
  obtain ⟨c₁, n1⟩ := n1 ι M number_field_polynomial_data_2 M0
  obtain ⟨A, hA⟩ := exists_nat_ge c₁
  obtain ⟨c₂, definable_formula_exists_arrays⟩ := definable_formula_exists_arrays ι
  obtain ⟨c₃, rel⟩ := rel r
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := weighted_norm_bound.logarithmic_size_estimate (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; fun_prop)
  refine ⟨c, fun E J θ g k _ X v T exists_dot_product_eq_1 admissible_polynomial_family_estimate hE dX blo_104 exists_preimage_of_mem_degree_zero hX wed_100 lo G => Bou_100.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  have index_weight := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have local_pair_relation : 0 < R := hR ▸ by positivity
  have is_compatible_lie_extension : 0 < N' := hN ▸ by positivity
  have entry_condition : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M P) → 0 ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T exists_dot_product_eq_1 admissible_polynomial_family_estimate exists_preimage_of_mem_degree_zero
  have hC : c₁ * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 exists_preimage_of_mem_degree_zero]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, auxiliary_polynomial_substitution_1, hB⟩ := power_growth_estimate_of_le_pow 𝒜 (fun P => complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have exists_kernel_vector_or_bounded_multiplier : ∀ (l : ι → ℤ) y, B ⟨mixed_monomial_coordinate l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨mixed_monomial_coordinate l, a2 l⟩ ⟨mixed_monomial_coordinate l, a2 l⟩ = 0 by simpa [this] using analytic_bound_half_ball auxiliary_polynomial_substitution_1 (fun x => (hB x).1) ⟨mixed_monomial_coordinate l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨mixed_monomial_coordinate l, a2 l⟩ ⟨mixed_monomial_coordinate l, a2 l⟩)
    have e : (⟨mixed_monomial_coordinate (t • l), a2 _⟩ : 𝒜) = t • ⟨mixed_monomial_coordinate l, a2 l⟩ := Subtype.ext (funext fun i => by simp [mixed_monomial_coordinate])
    have evr_100 := (abs_le.1 (hB ⟨mixed_monomial_coordinate (t • l), a2 _⟩).2).2
    have blm_100 := ((h1.1 _ _ (is_algebraic_of_mem_adjoin_1 E θ M (mixed_monomial_coordinate (t • l))) _ 0 (root_value_le_of_monic fun a => by
      obtain ⟨z, c, map_zeta_ratio_inv_action, e⟩ := uniformization_eq_scalar_mul_lift T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq M fun i => (a i : ℕ)) (exists_fraction_of_adjoin_eq 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, MatrixSubmoduleGeometry.D.phase_pow_eq_one_2 E M0 one_pos, mul_one, map_zeta_ratio_inv_action, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, reduce_vector_add, normalize_nat_smul_eq_cast M0, is_algebraic_of_polynomial_relation]
      simp [is_algebraic_of_mem_adjoin_1, PeriodUniformization, exists_integral_adjoint_separator, product_coefficient_zero])).2 exists_preimage_of_mem_degree_zero (exists_nonzero_dependent_rescaling ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at evr_100
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at evr_100 blm_100
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ mixed_monomial_coordinate n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (wed_100 j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, mixed_monomial_coordinate, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ mixed_monomial_coordinate n) = mixed_monomial_coordinate a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := exists_kernel_vector_or_bounded_multiplier a (φ n)
    rw [show (⟨mixed_monomial_coordinate a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have field_tower_derivation_property_of_uniformity : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ mixed_monomial_coordinate n) = mixed_monomial_coordinate a := by
    intro n hn
    obtain ⟨q, l, q0, h_loc_22139, hq⟩ := exists_simultaneous_dirichlet_approximation (v *ᵥ mixed_monomial_coordinate n) entry_condition
    refine ⟨q, -l, q0, h_loc_22139.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := eva_104 ι E J θ T
    obtain ⟨W, hW⟩ := curve_point_vanishing_of_fiber_hypotheses ((N' : ℝ) • ((q : ℝ) • v *ᵥ mixed_monomial_coordinate n + mixed_monomial_coordinate l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T exists_dot_product_eq_1) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have weighted_value_condition := definable_formula_exists_arrays E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ mixed_monomial_coordinate n + mixed_monomial_coordinate l)) (fun i => M • y i) T is_compatible_lie_extension (by linarith) ?_
      (fun σ hσ N is_compatible_lie_extension => ?_) (fun N is_compatible_lie_extension integral_exponent_matrix t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, h_loc_24935, h⟩ := transpose_mul_form_eq_form_mul ι E J _ _ (nsmulAddMonoidHom N').range N' _ W is_compatible_lie_extension (fun a => ⟨a, rfl⟩)
        (fun i => (MatrixSubmoduleGeometry.uniform_lie_comparison_holds ι E J).2.1 _ _ T.integral_of_derivation_valuation_bounds) hW fun m => (weighted_value_condition m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast local_pair_relation))) a⟩
      exact h_loc_24935 (hy ξ (by simpa only [hN, normalize_nsmul M0] using h))
    · have b := radical_certificate_le_card_cube hE (fun i j => (blo_104 i j).trans index_weight) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ mixed_monomial_coordinate n + mixed_monomial_coordinate l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N is_compatible_lie_extension n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show mixed_monomial_coordinate (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ is_compatible_lie_extension (c1 N σ u _ c is_compatible_lie_extension h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ mixed_monomial_coordinate n + mixed_monomial_coordinate l) = (t • N' • (q • φ n + ⟨mixed_monomial_coordinate l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N is_compatible_lie_extension ((hN ▸ dvd_mul_right _ _).trans integral_exponent_matrix)).imp_right fun h => h.trans ?_
      have evr_100 := (abs_le.1 (hB (t • N' • (q • φ n + ⟨mixed_monomial_coordinate l, a2 l⟩))).2).1
      generalize complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (Subtype.val _)) = z at evr_100 ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, exists_kernel_vector_or_bounded_multiplier, auxiliary_polynomial_substitution_1 _ ⟨mixed_monomial_coordinate l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at evr_100
      have blm_100 : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have def_100 := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left blm_100 (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at def_100
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, normalize_nsmul (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := mul_add_log_lt_sq (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans index_weight
  clear n1 definable_formula_exists_arrays a3 hR hN hQ lo G p0 exists_kernel_vector_or_bounded_multiplier
  have split_variable_equiv : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (field_tower_derivation_property_of_uniformity n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, auxiliary_polynomial_substitution_1 (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (analytic_bound_half_ball auxiliary_polynomial_substitution_1 (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have evr_100 := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ mixed_monomial_coordinate (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, mixed_monomial_coordinate, Pi.single_apply]] at evr_100
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(wed_100 j).2]
  · obtain ⟨e, a, e0, h⟩ := field_tower_derivation_property_of_uniformity b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩

end is_admissible_matrix.complex_span_of_rational_vectors
