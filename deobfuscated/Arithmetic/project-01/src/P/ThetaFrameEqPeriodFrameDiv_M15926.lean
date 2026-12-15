import P.TowerConstantsCombine_M58924
import P.Sized_M36488
import P.TwoSidedPhaseProductIdentity_M65540
import P.Core_M81692

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.RealPolynomialCoordinates ArithmeticAnalysis

open private finite_and_card_le norm_eq_theta_derivative_norm norm_eq_automorphic_norm norm_left_coordinate has_deriv_at_of_product from P.TowerConstantsBinaryOp_M16846

variable {g M : ℕ}

private theorem theta_base_fiber_comparison (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → FiniteRelationWitnesses (Fin g) M) {P₀ : genus_index_1 g} (h₀ : Adj_101 P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : ComplexBaseFiberFamily (Sym2 (Fin g) ⊕ Fin g) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) 2) S
      8 (4 * (g + 1))), X.Sized_1 (tower_constants_binary_op g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : genus_index_1 g, Adj_101 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = theta_value_at_level M P.1 ∧ X.fibre s ξ = the_102 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * theta_frame_value M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := finite_and_card_le (g := g) hM TwoSidedPhaseData.torsion_phase_transformation
  let := Fintype.ofFinite {s : TwoSidedPhaseData g M // s.torsion_phase_transformation}
  obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := TwoSidedPhaseData.gram_form_eq_divergence_pow (g := g) (M := M)
  obtain ⟨local_pair_relation, hR⟩ := theta_quadratic_bound_of_reduced g
  have hC := norm_theta_derivative_vector_le g hM (mul_ne_zero two_ne_zero local_pair_relation)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : TwoSidedPhaseData g M) (P : genus_index_1 g) : ℂ :=
    (of fun i t : Option (Fin g) => s.exists_complementary_rank_minor P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : TwoSidedPhaseData g M, has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (tower_constants_binary_op g M) fun ξ =>
      prod_units_zpow (symmetric_exponent_vector g M) ξ ^ (4 * (g + 1)) * (n * W s (symmetric_coordinate_matrix M ξ) ^ 4) := fun s => by
    have k := s.symmetric_coordinate_card_bound hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold tower_constants_binary_op; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : TwoSidedPhaseData g M) ξ, ThetaQuadraticLowerBound M (2 * period_matrix_size_bound g) (symmetric_coordinate_matrix M ξ) →
      (∀ r t, ‖s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t‖ ≤ tower_constants_binary_op g M) ∧
        ‖n * W s (symmetric_coordinate_matrix M ξ) ^ 4‖ ≤ tower_constants_binary_op g M := fun s ξ hξ => by
    have k := fun r t => (norm_eq_theta_derivative_norm hM s _ r t).trans_le (hC _ (ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ tower_constants_binary_op g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : TwoSidedPhaseData g M} {P Q Z}, s.PrescribedLocalFactors P Q → t.PrescribedLocalFactors P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.exists_complementary_rank_minor Q (.inl a) (.inl (.inl false))) = c • (fun a => t.exists_complementary_rank_minor Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.exists_complementary_rank_minor Q (.inr b) (.inl (.inl true))) = d • (fun b => t.exists_complementary_rank_minor Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_1 (.inl a) false).symm.trans (h₃.value_1 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_1 (.inr b) true).symm.trans (h₃.value_1 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.exists_nearby_value_with_bounded_finset f, h₁.exists_nearby_value_with_bounded_finset f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : ComplexBaseFiberFamily (Sym2 (Fin g) ⊕ Fin g) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) 2)
      {s : TwoSidedPhaseData g M // s.torsion_phase_transformation} 8 (4 * (g + 1)) :=
    { domain := {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1}
      reduced := {ξ | ReducedThetaPoint M (symmetric_coordinate_matrix M ξ)}
      base := fun s ξ a => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (symmetric_coordinate_matrix M ξ) ^ 4
      denominator := symmetric_exponent_vector g M
      filtered_independent_frame := χ
      isOpen := is_open_symmetric_matrix_domain
      isPreconnected := is_preconnected_symmetric_matrix_domain
      differential_identity := fun ξ hξ => (ReducedThetaPoint.reduced hξ).exi_130
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => symmetric_matrix_domain_add hξ ht
      left_witness := fun s a => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inl a) false⟩
      right_witness := fun s b => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inr b) true⟩
      exists_bound_scaled_gram_form := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₁.1
        exact ⟨coordinate_values, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := exists_curve_with_same_invariant hM h₂ h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, coordinate_values, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * period_matrix_size_bound g, tower_constants_binary_op g M,
        {ξ | ThetaQuadraticLowerBound M (2 * period_matrix_size_bound g) (symmetric_coordinate_matrix M ξ)}, fun ξ hξ => (hR M hM _ hξ).exists_auxiliary_constant local_pair_relation,
        fun ξ hξ => ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift local_pair_relation hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (ReducedThetaPoint.reduced hξ).exists_theta_norm_ge_half_1 hL
        obtain ⟨b, hb⟩ := ReducedThetaPoint.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 a).symm⟩, b,
          hb.trans_eq (norm_eq_theta_derivative_norm hM s.1 (symmetric_coordinate_matrix M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_reduced_theta_cover (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, is_compact_preimage_symmetric_matrix hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 _).trans_le
          ((ReducedThetaPoint.reduced hξ).period_exponential_decay hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * period_matrix_bound (symmetric_coordinate_matrix M ξ).1)]
      coordinate_pair_ne_zero := by
        obtain ⟨ξ, rfl⟩ := exists_symmetric_coordinates hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_eq_automorphic_norm hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      abs_diff_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [symmetric_coordinates_add_smul] at hc hd
        refine eq_zero_of_symmetric_matrix_eq_zero hM ((ReducedThetaPoint.reduced hξ).matrix_polynomial_directional_deriv hL
          (symmetric_coordinate_matrix_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ tower_constants_binary_op g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold tower_constants_binary_op; omega)
  have sized : X.Sized_1 (tower_constants_binary_op g M) :=
    { card := ⟨by omega, by unfold tower_constants_binary_op; omega, by unfold tower_constants_binary_op; omega, by
        rw [← Nat.card_eq_fintype_card, tower_constants_binary_op]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, symmetric_exponent_vector, Finsupp.degree_eq_sum])
        (by unfold tower_constants_binary_op; omega)
      base := fun s a => by simpa using (s.1.symmetric_minor_inl hM (.inl a) false).mono (B := tower_constants_binary_op g M) (by omega)
      fibre := fun s b => by simpa using (s.1.symmetric_minor_inl hM (.inr b) true).mono (B := tower_constants_binary_op g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift local_pair_relation (le_trans (by unfold tower_constants_binary_op; omega) hB) ht
        exact ⟨ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.weighted_phase_mem hO (.inl a) false
      fibre := fun s b => by simpa using s.1.weighted_phase_mem hO (.inr b) true
      form := fun s => by
        have k := s.1.two_sided_phase_product_identity hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := exists_symmetric_coordinates hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem differentiable_theta_value_3 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) :
    Differentiable ℂ fun z => the_102 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (field_range_le_of_ratios_generate b)
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have e : (fun z => the_102 M Ω z b) = fun z => complex_relation_coefficient b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (orbit_term_inr (P := (Ω, eve_101 Ω a)) h b) (.inl (.inl true))
    simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_summand_1,
      quadratic_feature_vector, one_mul] at e
    have e' := (theta_term_translation h.1 (field_range_le_of_ratios_generate b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (ex_ne_zero_2 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem theta_frame_eq_period_frame_div {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel_1 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → Der_100 g M) :
    theta_frame_value M f (τ, z) = period_frame_value M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (the_102 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => the_102 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, period_frame_value, ← e, theta_frame_value]
  congr 1
  ext s t
  cases t with
  | none => simp [theta_value_derivative_vector, matrix_polynomial_eval]
  | some j =>
    have d := ((differentiable_theta_value_3 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, theta_value_derivative_vector, matrix_polynomial_eval, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem polynomial_pair_spec :
    uniform_length_degree_bounds genus_bound_3 core_height_bound := by
  intro g
  refine ⟨by unfold genus_bound_3 matrix_dimension_bound_1; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * matrix_dimension_bound_1 g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : coordinate_approximation_bound (level_parameter_bound g M) (polynomial_size_majorant (tower_constants_combine g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : genus_index_1 g × ℂˣ × ℂˣ | Siegel_1 d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * theta_value_at_level M d.1.1 c)
        fun c => (d.2.2 : ℂ) * the_102 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * theta_frame_value M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : genus_index_1 g | Siegel_1 P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold level_parameter_bound cone_polynomial_height_bound
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := theta_base_fiber_comparison (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine coordinate_approximation_bound.approximation_of_scaled_pow (pow_ne_zero _ hM.ne') four_ne_zero ((X.cyc_100 hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.residue_specialization_of_core
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← theta_frame_eq_period_frame_div hτ]
  exact h₃ ((τ, z), s, t) hτ

end NumberFieldEmbeddings_1
