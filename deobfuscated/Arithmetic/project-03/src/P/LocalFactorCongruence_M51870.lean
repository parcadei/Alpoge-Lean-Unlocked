module
public import P.ExistsSeqLiftWithAlgebraicExtension_M54927
public import P.OrderAtPlaceEqNegOrderDeriv_M44045
public import P.LabelledFamilyValueTriple_M83537
public import P.FrobeniusSubstitutionBound_M20325

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace ApproximateRootTranslations

variable {g d : ℕ} (X : ApproximateRootTranslations g d) {c : ℕ}

abbrev polarization_single_add_sub : Isr_100 X.exists_seq_lift_with_algebraic_extension X.L := ((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L X.x)

def labelled_polynomial_condition {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  SmoothPlanePresentation X.polarization_single_add_sub (fun i => algebraMap X.K X.L (monomial_triple e la i))
    (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))

def field_coordinate_relations {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L,
    iterated_derivative_bound (algebraMap X.K X.L (triple_invariant (monomial_triple e la))) (algebraMap X.K X.L (ternary_expression (monomial_triple e la)))
      (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) P ∨
    iterated_derivative_bound (algebraMap X.K X.L (triple_invariant (monomial_triple e la'))) (algebraMap X.K X.L (ternary_expression (monomial_triple e la')))
      (G'.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) P

structure ReducedPolynomialRepresentative (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  of_forall_coeff_eval : bivariate_total_degree_le_1 (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * rat_func_derivation X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem map_bivariate_to_algebraic_closure :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective)

private theorem aeval_aeval_map_algebra_map (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem algebra_map_triple_invariant (s : Fin 3 → X.K) :
    algebraMap X.K X.L (triple_invariant s) = triple_invariant fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem algebra_map_ternary_expression (s : Fin 3 → X.K) :
    algebraMap X.K X.L (ternary_expression s) = ternary_expression fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem tuple_condition_algebra_map : valuation_tuple_condition X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L X.x) :=
  algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental

theorem polarization_degree (hg : 2 ≤ g) : X.polarization_single_add_sub.degree = (8 * g - 8 : ℕ) := by
  have hd := (derivation_dimension_eq (tuple_condition_algebra_map (X := X))).1
  rw [X.integral_basis_comparison] at hd
  rw [polarization_single_add_sub, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem algebra_map_monomial_triple (i : Fin 3) :
    algebraMap X.K X.L (monomial_triple e la i) = monomial_triple (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [monomial_triple, labelled_family_value, map_sum]

theorem exists_labelled_polynomial {G₁ : X.exists_seq_lift_with_algebraic_extension[X][Y]}
    (h : SmoothPlanePresentation X.polarization_single_add_sub (monomial_triple (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) = G₁ ∧ X.labelled_polynomial_condition e la G := by
  have hm : monomial_triple (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (monomial_triple e la i) :=
    funext fun i => (algebra_map_monomial_triple i).symm
  rw [hm] at h
  have hp := h.energy_gap_le_perturbed_norm_sq
  rw [← algebra_map_triple_invariant, ← algebra_map_ternary_expression] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.exists_supported_symplectic_reduction (F := X.F)
  exact ⟨G₀, hG₀, by rw [labelled_polynomial_condition, hG₀]; exact h⟩

theorem labelled_polynomial_condition.coordinate_data_of_field_condition (h : X.labelled_polynomial_condition e la G) :
    PlaneFunctionFieldPresentation (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have hp := hc.energy_gap_le_perturbed_norm_sq
  rw [← algebra_map_triple_invariant, ← algebra_map_ternary_expression] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.exists_supported_symplectic_reduction (F := X.F)
  rwa [map_bivariate_to_algebraic_closure hG₀] at h₀

theorem labelled_polynomial_condition.nat_degree_eq (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) : G.natDegree = 8 * g - 8 := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have := hc.nat_degree_eq
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective),
    polarization_degree hg] at this
  exact_mod_cast this

theorem labelled_polynomial_condition.of_forall_coeff_eval (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) : bivariate_total_degree_le_1 (8 * g - 8) G := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have ht := hc.degree_condition_2
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective),
    h.nat_degree_eq hg] at ht
  exact ht.matrix_bound_of_split_map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective

theorem labelled_polynomial_condition.local_factor_congruence (h : X.labelled_polynomial_condition e la G) : monomial_triple e la 0 ≠ 0 ∧
    aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (derivative G) ≠ 0 ∧
    rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ≠ 0 := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have hy := hc.energy_gap_le_perturbed_norm_sq.derivative_ne_zero_iff.2 hc.valuation_growth_of_transcendental
  rw [← algebra_map_triple_invariant, ← algebra_map_ternary_expression, derivative_map, aeval_aeval_map_algebra_map] at hy
  have hx := (parameter_iff_derivation_ne_zero tuple_condition_algebra_map).1 hc.valuation_growth_of_transcendental
  rw [← algebra_map_triple_invariant, ← map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.local_factor_congruence.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem exists_related_labelled_polynomials (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.exists_etale_factorization_1 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.labelled_polynomial_condition e la G ∧ X.labelled_polynomial_condition e la' G' ∧
      X.field_coordinate_relations e la la' G G' ∧
      ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L, P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (monomial_triple e la 0)) + X.polarization_single_add_sub P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : monomial_triple (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (monomial_triple e la i) := funext fun i => (algebra_map_monomial_triple i).symm
  have lie_bracket_eq_zero_of_ne : Submodule.span X.exists_seq_lift_with_algebraic_extension (Set.range fun a => algebraMap X.K X.L (e a)) = galois_double_theta_translate X.polarization_single_add_sub :=
    span_mapped_basis_eq_power_span X.transcendental he
  have hg' : 2 * prime_matrix_condition_of_siegel_geometry X.exists_seq_lift_with_algebraic_extension X.L + 1 ≤ 8 * g - 8 := by rw [X.integral_basis_comparison]; omega
  obtain ⟨la, la', G₁, group_eq, h₁, h₁', h_loc_23654, -, hcov⟩ :=
    exists_smooth_plane_presentations (polarization_degree hg) hg' (polynomial_ring_condition_char_zero _ c) hc lie_bracket_eq_zero_of_ne
  obtain ⟨G, hG, hco_100⟩ := exists_labelled_polynomial h₁
  obtain ⟨G', hG', h_loc_11998⟩ := exists_labelled_polynomial h₁'
  refine ⟨la, la', G, G', hco_100, h_loc_11998, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, algebra_map_triple_invariant, algebra_map_ternary_expression] using hcov P
  · rw [algebra_map_monomial_triple]
    exact h_loc_23654 P

theorem labelled_polynomial_condition.exists_separable_polynomial_relation (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) {s : X.K} (hs : s ∈ X.exists_etale_factorization_1 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ bivariate_total_degree_le_1 (8 * g - 8) A ∧
      s / monomial_triple e la 0 * aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (derivative G) =
        aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) A := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective
  have hs' : algebraMap X.K X.L s ∈ galois_double_theta_translate (((1 : ℕ) : ℤ) • X.polarization_single_add_sub) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, h_loc_3709, hqt, hq⟩ :=
    hc.energy_gap_le_perturbed_norm_sq.exists_bivariate_remainder_of_degree_lt hc.degree_condition_2 hc.valuation_growth_of_transcendental ((hc.mem_translate_iff_constant_section 1 _).1 hs')
  have hp := hc.energy_gap_le_perturbed_norm_sq
  rw [natDegree_map_eq_of_injective hinj, h.nat_degree_eq hg, Nat.add_sub_cancel_left] at hqt
  rw [← algebra_map_triple_invariant, ← algebra_map_ternary_expression] at hp hq
  rw [derivative_map, aeval_aeval_map_algebra_map, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, h_loc_2200⟩ := hp.frobenius_substitution_bound (F := X.F) h_loc_3709 hq.symm
  subst hA
  refine ⟨A, ?_, hqt.matrix_bound_of_split_map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective, h_loc_2200.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.nat_degree_eq hg] at h_loc_3709
  exact h_loc_3709

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
