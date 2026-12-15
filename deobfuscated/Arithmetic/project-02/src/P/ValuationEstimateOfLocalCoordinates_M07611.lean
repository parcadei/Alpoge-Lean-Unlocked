import P.HeightOneBoundExplicit_M35885
import P.ModelLiftingPrinciples_M65371

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 scalar_extension_condition_1 has_bounded_polynomial_representation.V Module NumberField IsDedekindDomain IntermediateField Filter

def effective_growth_condition (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.prime_matrix_condition_of_siegel_geometry → C.uniform_mordell_bound_1 S →
    bounded_extension_condition_2 F C.field (8 * C.prime_matrix_condition_of_siegel_geometry - 8) (A (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F) * prime_set_weight F S)

theorem lie_word_functional_of_degree {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : rational_bivariate_degree_condition k L g) : Mie_100 k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem genus_eq_of_representation (exists_uniformization_lattice : dedekind_local_condition_1) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : rational_bivariate_degree_condition k L g) : has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry k L = g := by
  have := lie_word_functional_of_degree h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := L)
  obtain ⟨m, hm, exi_138⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (exists_monic_division_degree_bound k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [degree_eq_finrank tr]
  have key (P : PadicComplexValuation k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (exists_monic_division_degree_bound k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (exists_monic_division_degree_bound k φ)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le φ) 0 := by simp [negPart_def, local_order_eq_valuation_exponent]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.valuation_pow_degree_le_of_total_degree_le φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.valuation_exponent_nonneg φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.valuation_eq_exp_neg_valuation_exponent ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.valuation_eq_exp_neg_valuation_exponent ne,
        WithZero.exp_nsmul]
  have eq : bounded_degree_values k φ m = galois_double_theta_translate (m • (exists_monic_division_degree_bound k φ)⁻) := by
    ext f
    rw [(exists_uniformization_lattice k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, mem_divisor_space_iff]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.valuation_exponent_nonneg _).1 (P.order_constant_eq_zero c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := exists_coefficient_list W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (exists_monic_division_degree_bound k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, lie_residual_commutes, ← eq] at this
  omega

theorem GeometricAuxiliaryHypotheses.valuation_estimate_of_local_coordinates (T : GeometricAuxiliaryHypotheses) {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      Mie_100 (AlgebraicClosure F) L ∧ has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L = C.prime_matrix_condition_of_siegel_geometry ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.frobenius_lift_condition (l.valuation F).valuationSubring → prime_field_compatibility C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.differential_membership_iff F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.embedded_intermediate_field F C.field (AlgebraicClosure F)
  have up := T.dedekind_domain_condition_12 F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.algebra_condition F C.field _ L fn inferInstance top).1, lie_word_functional_of_degree up,
    genus_eq_of_representation T.standard up, fun l good => ?_⟩
  obtain ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, _, _, _, _, W, ρ, τ, x, exists_theta_mem_mul_with_smul_identity, polynomial_from_coefficients, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.intermediate_field_valuation_data F C.field _ L _ _ top gen ((T.tate_normal_form_coordinates F C _ _ (T.valuation_subring_of_subalgebra F l)).1 good)
  let R : ResidueFieldSpecialization (AlgebraicClosure F) L analytic_growth_bound_of_local_estimates ArithmeticCompatibility := ⟨W, ρ, τ, exists_theta_mem_mul_with_smul_identity, (T.exists_composite_valuation_subring L ArithmeticCompatibility W ρ ⊤ exists_theta_mem_mul_with_smul_identity).1, polynomial_from_coefficients, const⟩
  have res (f : W) : R.exists_surjective_residue_map_1 f = ρ f := ResidueFieldSpecialization.residue_factorization_eq_coordinate_hom (R := R) f
  refine ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, _, _, _, ‹_›, lie_word_functional_of_degree low, R, fun a => (base a).trans (T.valuation_subring_of_subalgebra F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (genus_eq_of_representation T.standard up).trans (genus_eq_of_representation T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.exists_surjective_residue_map_1 ha).trans (res f)⟩

theorem effective_growth_of_pointwise_shafarevich_bound (T : GeometricAuxiliaryHypotheses) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → effective_shafarevich_bound g d (A (g + d))) : effective_growth_condition A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.valuation_estimate_of_local_coordinates C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem uniform_mordell_bound_of_integral_lattice (T : GeometricAuxiliaryHypotheses) (h : integral_lattice_condition) : uniform_mordell_bound_statement := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, adjoint_mul_vec_eq_zero, red⟩ := T.valuation_estimate_of_local_coordinates C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (adjoint_mul_vec_eq_zero.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end w_arith.SmoothCurve_1
