import P.IndependentResidueFamily_M16444
import P.AnalyticParametrization_M78877
import P.WeightedIrreducibilityBounds_M97843
import P.AlgebraicRelationOfCofiniteSpecializat_M87200
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.WeightLtOfBoundaryBound_M52827

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix finite_scale_index finite_scale_index.RankedValueSpace IntermediateField AckermannBounds_1

def graded_growth_condition (F : ℕ → ℕ) : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 R, Top.is_admissible_form D → prime_finset_condition_6.root_coordinate_condition_1 R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis D.n l) (P : transform_compatible D.n ℂ),
  projective_point_field_condition H.L (F R) ∧ prime_finset_condition_6.WeightedIrreducibilityBounds (F R) P ∧ growth_subalgebra.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, growth_subalgebra.LocalProjectiveCoordinates H x → P *ᵥ x ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ)))
namespace IntegralPolynomialExtensions_1
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : IsHypersurfacePresentation}
theorem projective_point_field_condition_mono_1 {L : IntegralLieBracket n} (h : projective_point_field_condition L R) (l : R ≤ R') : projective_point_field_condition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem height_growth_bounds_mono_2 (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' := ⟨h.1.trans l, projective_point_field_condition_mono_1 h.2.1 l, fun j => is_dependent_over_set_mono_1 (h.2.2 j) l⟩
theorem complexity_bound_mono {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : PolynomialMethods.C.HasComplexityBound R ρ a) (l : R ≤ R') : PolynomialMethods.C.HasComplexityBound R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem finite_matrix_presentation_mono {C : D.LevelIndexedCoordinateFamily} {s K N} {a : integral_matrix_polynomial_bound.IntegerRingDomain C s K N} (h : PolynomialMethods.C.FiniteMatrixPresentation R a) (l : R ≤ R') : PolynomialMethods.C.FiniteMatrixPresentation R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PolynomialMethods.K.P.expression_bound_condition_mono p.2.2 l⟩, ⟨is_dependent_over_set_mono_1 q.1 l, q.2⟩, complexity_bound_mono u l, fun i => complexity_bound_mono (v i) l,
    fun b => ⟨(w b).1, fun i => complexity_bound_mono ((w b).2.1 i) l, fun i => complexity_bound_mono ((w b).2.2 i) l⟩⟩
theorem integral_residue_family_mono {C : D.LevelIndexedCoordinateFamily} {g : LocalSubgroupData D C} (h : IndependentResidueFamily R g) (l : R ≤ R') : IndependentResidueFamily R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨height_growth_bounds_mono_2 a l, b.trans l, projective_point_field_condition_mono_1 c l, projective_point_field_condition_mono_1 d l, fun i j => is_dependent_over_set_mono_1 (e i j) l, f.trans l, fun x y => finite_matrix_presentation_mono (k x y) l⟩
theorem dependent_block_coordinate {q : ℚ} (h : is_dependent_over_set R q) : is_dependent_over_set R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem dependent_range_iff_algebraic {z : ℂ} (h : is_dependent_over_set R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem frobenius_semilinear_generation (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) {U : RootCorootAxioms n} (h : prime_finset_condition_6.InvariantLieSubalgebra R U) (l : R.factorial * R ≤ R') : fib_100.finite_index_span_condition U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (arithmetic_valuation_condition_holds R _ (dependent_block_coordinate (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem indicator_transform_le_smul (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (g.le R)
theorem iterate_le_of_le_ninety_nine (g : GradedFractionGenerators F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ mem_succ_of_bounded_iteration F R := Function.monotone_iterate_of_id_le (indicator_transform_le_smul g) h R
theorem definable_vector_combination (g : GradedFractionGenerators F) (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) {c 𝔱} (h : prime_finset_condition_6.root_coordinate_condition_1 R D c 𝔱) : M.TorsionUniformization_1 D c 𝔱 (F R) :=
  ⟨height_growth_bounds_mono_2 h.1 (indicator_transform_le_smul g R), h.2.1, fun j => is_dependent_over_set_mono_1 (h.2.2.2 j.1) (indicator_transform_le_smul g R), frobenius_semilinear_generation arithmetic_valuation_condition_holds h.2.2.1
    ((NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter h.1.1 (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) h.1.1 le_rfl) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))).trans (g.le R))⟩
theorem exists_base_coordinates_of_galois_stable_line {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem graded_fraction_submodule_bound {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) (exists_bounded_conjugate_fields : K.power_series_valuation_hypothesis) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (nm : ∀ D R, HeightGrowthBounds D R → (S.C D).r 3 ≤ F R)
    (sl : prime_finset_condition_6.scale_valuation_restriction_condition F) {G : ℕ → ℕ} (exists_generators_and_derivations : graded_growth_condition G) (admissible_polynomial_family_estimate : ∀ R, G R ≤ F^[4] R)
    (mod : M.uniform_valuative_condition F S fun R 𝒢 => ∀ a ∈ 𝒢, PolynomialMethods.C.FiniteMatrixPresentation R a) (all : M.even_theta_integrality F S) :
    theta_relation_condition (mem_succ_of_bounded_iteration F) S := fun D R sd complexity_select_option => by
  obtain ⟨𝔱, b⟩ := (sl D R sd complexity_select_option).1
  have blm_100 := definable_vector_combination g arithmetic_valuation_condition_holds b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, add_le_mul_add_div, h5, abv_100, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, h7, h_loc_9582⟩ :=
    mod D _ 𝔱 1 _ blm_100 one_pos (le_trans (by norm_num) blm_100.1.1)
  obtain ⟨l₀, H₀, P₀, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := exists_generators_and_derivations D 𝔱 _ complexity_select_option b
  have dyadic_quadratic_valuation_bound := And.intro ad_cube_apply_eq_ad_apply (And.intro number_field_polynomial_data_2 (And.intro (fun i j => dependent_range_iff_algebraic (dot_product_singleton_words i j)) core_condition_22))
  have u := admissible_polynomial_family_estimate (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (indicator_transform_le_smul g) (by omega : 0 ≤ 4) _
  have mem_subfield_of_algebraic_sequence : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (indicator_transform_le_smul g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, -, four_tuple_coordinates, -⟩ := exists_bounded_conjugate_fields _ {z | is_dependent_over_set (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have unit_equation_ratio_height_le := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.exists_germ_in_orbit (F^[4] (F R))) => exists_base_coordinates_of_galois_stable_line h a (four_tuple_coordinates.ge ha)
  have determinant_product_equations_of_fintype := fun σ h a (ha : a ∈ K) => unit_equation_ratio_height_le σ h a (adjoin.mono ℚ _ _ (fun _ y => is_dependent_over_set_mono_1 y mem_subfield_of_algebraic_sequence) (mul_vec_eq_zero_of_det_ne_zero ha))
  have t1 : F R ≤ mem_succ_of_bounded_iteration F R := iterate_le_of_le_ninety_nine (k := 1) g (by omega)
  have matrix_submodule_bound_combined : F (F (F R)) ≤ mem_succ_of_bounded_iteration F R := iterate_le_of_le_ninety_nine (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, abv_100, h7⟩, l₀, H₀, P₀, dyadic_quadratic_valuation_bound⟩, ζ, integral_residue_family_mono ⟨height_growth_bounds_mono_2 b.1 u0,
    (nm D R sd).trans u0, projective_point_field_condition_mono_1 s1 mem_subfield_of_algebraic_sequence, projective_point_field_condition_mono_1 m1 u, fun i j => is_dependent_over_set_mono_1 (dot_product_singleton_words i j) u, s2.trans mem_subfield_of_algebraic_sequence,
    fun a y => finite_matrix_presentation_mono (determinant_product_equations_of_pos a y) mem_subfield_of_algebraic_sequence⟩ (iterate_le_of_le_ninety_nine (k := 5) g (by omega)),
    is_dependent_over_set_mono_1 map_zeta_ratio_inv_action ((NumberFieldPolynomials_5.level_bound_mono (by omega)).trans ((g.le _).trans (iterate_le_of_le_ninety_nine (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_loc_10734, w, valuation_le_pow_of_mem_pow, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := exists_bounded_degree_coefficients.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_loc_10734, w, valuation_le_pow_of_mem_pow, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_loc_9582 p (by omega) w).2 fun a ha wed_100 => e.weight_lt_of_boundary_bound.2 (by
    have := (v'.fr a).2 ((valuation_le_pow_of_mem_pow a).1 wed_100)
    rwa [determinant_product_equations_of_fintype _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(exists_bounded_degree_coefficients.2 p e).2.2.1.2, v', h_loc_10734, valuation_le_pow_of_mem_pow⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, abv_100, h7⟩, l₀, H₀, P₀, dyadic_quadratic_valuation_bound, δ, 𝒜, Φ, ⟨n0, determinant_product_equations_of_fintype _ hz, fun i j =>
    unit_equation_ratio_height_le _ hz _ (subset_adjoin _ _ (is_dependent_over_set_mono_1 (dot_product_singleton_words i j) u))⟩, sp, cr, a.1, a.2, add_le_mul_add_div⟩, rfl, rfl⟩

end IntegralPolynomialExtensions_1
end PolynomialMethods.ArithmeticPolynomial_4
