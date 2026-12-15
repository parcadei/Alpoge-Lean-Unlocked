module
public import P.UniformizerValuationBelowOne_M23183
public import P.NextCoeffMapOfMonic_M83132
public import P.FinrankAdjoinLeCardOfGaloisLabels_M69993

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]
set_option linter.unusedSectionVars false

theorem weighted_submodule_valuation_condition {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_finite_rat_func_tower ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem linear_map_bracket_condition (d : Derivation k F F) (P : PadicComplexValuation k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := exists_polynomial_fraction_unit_denominator (transcendental_of_order_one P P.uniformizer_spec.2.1) (separable_of_uniformizer P P.uniformizer_spec.2.1)
  obtain ⟨s1, s2⟩ := hs P (uniformizer_valuation_below_one P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => derivation_bound_of_approximation d P (uniformizer_valuation_below_one P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := exists_residue_add_uniformizer_mul P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.uniformizer_spec.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (uniformizer_valuation_below_one P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem order_one_ne_zero_and_val_eq (P : PadicComplexValuation k F) {u : F} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hu
  exact ⟨this, by rw [P.valuation_eq_exp_neg_valuation_exponent this, hu, P.uniformizer_spec.1]⟩

theorem valuation_deriv_unit_mul_pow {d : Derivation k F F} (hd : d ≠ 0) (P : PadicComplexValuation k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (derivation_eq_zero_of_separable_generator (separable_of_uniformizer P P.uniformizer_spec.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (linear_map_bracket_condition d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (uniformizer_valuation_below_one P))

theorem valuation_derivative_uniformizer_1 {d : Derivation k F F} (hd : d ≠ 0) (P : PadicComplexValuation k F) {u : F} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (derivation_eq_zero_of_separable_generator (separable_of_uniformizer P P.uniformizer_spec.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (order_one_ne_zero_and_val_eq P hu).2, div_self ((P.1.ne_zero_iff).2 (uniformizer_ne_zero_3 P))]
  refine ⟨fun e => hd (derivation_eq_zero_of_separable_generator (separable_of_uniformizer P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (uniformizer_ne_zero_3 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (linear_map_bracket_condition d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (uniformizer_valuation_below_one P))

theorem shifted_factor_product_ne_zero [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := finite_dimensional_adjoin_transcendental hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (derivation_eq_zero_of_separable_generator inferInstance d e)

theorem exists_frame_of_nonzero_derivation {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, frame_valuation_condition_1 d W := by
  obtain ⟨t, t₁, t₂⟩ := exists_minimal_prime_separators (k := k) (F := F)
  obtain ⟨s, hs⟩ := exists_polynomial_fraction_unit_denominator t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (derivation_eq_zero_of_separable_generator t₂ d e)
  have fin : ∀ f : F, {P : PadicComplexValuation k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · simp
    exact (finite_valuation_ne_one pair_eq_code_of_equality).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.valuation_pow_degree_le_of_total_degree_le (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (finite_valuation_ne_one t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.valuation_pow_degree_le_of_total_degree_le (d P.u) = 0 by
    rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, (derivation_bound_of_approximation d P c.1.1 s1 c.2.le c.1.2 (uniformizer_valuation_below_one P).le (s2 _ (uniformizer_valuation_below_one P).le)).antisymm
      (c.2.ge.trans (linear_map_bracket_condition d P c.1.1)), WithZero.log_one, neg_neg])

theorem graded_analytic_of_add {W D : Isr_100 k F} (h : LevelIndexedCoordinateFamily (W + D)) (hD : D ∈ relative_derivation_submodule k F) : LevelIndexedCoordinateFamily W := fun E => by
  rw [h E, add_sub_right_comm, lie_residual_add_relative hD]

theorem frame_valuation_condition_1.iff_exists_bounded_block_data [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : Isr_100 k F}
    (h : frame_valuation_condition_1 d W) : LevelIndexedCoordinateFamily W := by
  classical
  obtain ⟨t, ht, -⟩ := exists_minimal_prime_separators (k := k) (F := F)
  have t0 := shifted_factor_product_ne_zero hd ht
  have : Mie_100 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have h_loc_10610 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨h_loc_16306, W₀, h₀⟩ := exists_prescribed_valuation_values (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := exists_generator_ratio_family (RatFunc.adjoin_X (K := k))
  have symmetric_shear_conjugation := invariant_eq_zero_of_simple_generator (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • field_range_le_of_ratios_generate (e none)).degree = 0 := by simp [h₀.iff_exists_bounded_block_data.finrank_adjoin_le_card_of_galois_labels.1, symmetric_shear_conjugation]
  obtain ⟨f, pair_eq_code_of_equality, hf⟩ := mem_principal_submodule_iff.1 (mem_submodule_of_degree_zero dg (by
    have := local_section_differential (W₀ + 2 • field_range_le_of_ratios_generate (e none))
    rw [dg, symmetric_shear_conjugation] at this
    omega))
  have key : ∀ (Q : PadicComplexValuation k F) (π : RatFunc k), ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le π = 1 →
      Q.valuation_pow_degree_le_of_total_degree_le (d (φ π)) = (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.valuation_pow_degree_le_of_total_degree_le (φ π) = (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).e Q := ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).subgroup_invariant_map_injective Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).ramification_index_pos Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (order_one_ne_zero_and_val_eq _ hπ).1
    have u0 := pow_ne_zero (n + 1) (uniformizer_ne_zero_3 Q)
    have := valuation_deriv_unit_mul_pow hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.valuation_eq_exp_neg_valuation_exponent p0, o, hn, map_pow, Q.uniformizer_spec.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, this, ← PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, Q.valuation_exponent_mul (pow_ne_zero _ (uniformizer_ne_zero_3 Q)) (valuation_derivative_uniformizer_1 hd Q Q.uniformizer_spec.2.1).1,
      ← zpow_natCast, Q.valuation_exponent_zpow_1, Q.uniformizer_spec.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := exists_annihilator_of_ramification (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ) h₀ (W := W + (exists_monic_division_degree_bound k (d t) + exists_monic_division_degree_bound k (φ f))) fun Q => by
    have a := congrArg (· ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).exists_residue_specialization Q)) hf
    have b : Q.valuation_pow_degree_le_of_total_degree_le (φ f) = _ := (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).subgroup_invariant_map_injective Q f
    simp only [local_order_eq_valuation_exponent, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).exists_residue_specialization Q)
    cases o with
    | none =>
      have first_variable_not_mem_ideal : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1, e₁]; rfl)
      have c' : Q.valuation_pow_degree_le_of_total_degree_le t = -(DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).e Q := 
        h_loc_10610 ▸ ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials φ).subgroup_invariant_map_injective Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, h_loc_10610, d.leibniz_inv, smul_eq_mul, neg_mul, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, Valuation.map_neg, ← PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le,
        Q.valuation_exponent_mul (pow_ne_zero _ (inv_ne_zero first_variable_not_mem_ideal)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.valuation_exponent_zpow_1, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← local_order_eq_valuation_exponent, e₂]
        simp)
      rw [map_sub, h_loc_10610, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact graded_analytic_of_add hω.iff_exists_bounded_block_data (add_mem (mem_principal_submodule_iff.2 ⟨_, t0, rfl⟩)
    (mem_principal_submodule_iff.2 ⟨_, (_root_.map_ne_zero φ).2 pair_eq_code_of_equality, rfl⟩))

end has_bounded_polynomial_representation.V

end
