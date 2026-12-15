module
public import P.Value_M01369
public import P.WeightedHomogeneousPairRule_M33921

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e)

omit C in
theorem map_aeval_aeval_1 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem transcendental_x_coord (c : s.σ.Γ) : Transcendental X.F (C.x_coord c) :=
  (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition.transcendental

theorem mul_coordinate_derivation_eq_one (c : s.σ.Γ) :
    rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (rat_func_derivation X.F X.x (C.x_coord c)) = 1 := by
  have hx := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental
  have hu := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L (C.transcendental_x_coord c)
  rw [map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental, mul_comm, ← rat_func_derivation_chain_rule hx hu, rat_func_derivation_self_1 hx]

theorem bivariate_eval_map (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.ReducedPolynomialRepresentative (C.x_coord c) (C.affine_y c) (C.G c) k w N) :
    bivariate_eval_term (algebraMap X.K X.L (C.x_coord c)) (algebraMap X.K X.L (C.affine_y c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) s.σ.eight_times_genus_sub_one k
        (N.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) =
      algebraMap X.K X.L w * rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.smooth_coordinates_of_affine_open c).local_factor_congruence
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.mul_coordinate_derivation_eq_one c
  have hP' : algebraMap X.K X.L (C.regular_away_from_pole_criterion c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [bivariate_eval_term, derivative_map, map_aeval_aeval_1, map_aeval_aeval_1,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (rat_func_derivation X.F X.x (C.x_coord c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.eight_times_genus_sub_one = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.x_coord c) (C.affine_y c) N))) * h3 +
    rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem triple_invariant_algebra_map (u : Fin 3 → X.K) :
    triple_invariant (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (triple_invariant u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem ternary_expression_algebra_map (u : Fin 3 → X.K) :
    ternary_expression (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (ternary_expression u) :=
  (map_div₀ _ _ _).symm

theorem section_value_of_reduced_representative {Nf : s.σ.FilteredRationalSection → X.F[X][Y]} {W : s.σ.FilteredRationalSection → X.K} (u : s.σ.FilteredRationalSection)
    (hN : X.ReducedPolynomialRepresentative (C.x_coord s.σ.subfield_degree_condition_holds_1) (C.affine_y s.σ.subfield_degree_condition_holds_1) (C.G s.σ.subfield_degree_condition_holds_1) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.section_value (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) u =
      algebraMap X.K X.L (W u) *
        rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.bivariate_eval_map _ hN

theorem valuation_cover_of_finite_family {Nf : s.σ.FilteredRationalSection → X.F[X][Y]} {W : s.σ.FilteredRationalSection → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.exists_etale_factorization_1 (s.σ.wt u))
    (hN : ∀ u, X.ReducedPolynomialRepresentative (C.x_coord s.σ.subfield_degree_condition_holds_1) (C.affine_y s.σ.subfield_degree_condition_holds_1) (C.G s.σ.subfield_degree_condition_holds_1) (s.σ.wt u)
      (W u) (Nf u))
    (h_loc_84 : ∀ c j, W (s.σ.s c j) = t • monomial_triple e (la c) j) :
    s.σ.PolynomialReconstructionConditions (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) ∧
      (∀ c, s.σ.x_coord (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) c = algebraMap X.K X.L (C.x_coord c)) ∧
      ∀ c, s.σ.affine_y (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) c = algebraMap X.K X.L (C.affine_y c) := by
  have hu0 := C.transcendental_x_coord s.σ.subfield_degree_condition_holds_1
  have h_le_2560 : ∀ c j, s.σ.chart_coordinate (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1))
      (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) c j =
      algebraMap X.F X.exists_seq_lift_with_algebraic_extension t • (algebraMap X.K X.L (monomial_triple e (la c) j) *
        rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.section_value_of_reduced_representative (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.weight_eq_four c j, h_loc_84 c j] at h
    rw [ValuativeRankOneBounds.chart_coordinate, ← s.σ.weight_eq_four c j]
    refine h.trans ?_
    rw [s.σ.weight_eq_four c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.exists_seq_lift_with_algebraic_extension X.L]
    ring
  have hmem : ∀ u, s.σ.section_value (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1))
      (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) u ∈
      power_span_1 X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (s.σ.wt u) := by
    intro u
    rw [C.section_value_of_reduced_representative u (hN u), ← map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L hu0, ← map_pow, ← map_mul]
    exact (mem_iff_derivation_power_mul_mem X.transcendental hu0).1 (hW u)
  have key := ValuativeRankOneBounds.ternary_expression_bound (k := X.exists_seq_lift_with_algebraic_extension) (K := X.L) (σ := s.σ) X.integral_basis_comparison
    (algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (monomial_triple e (la c) j))
    (fun c => C.smooth_coordinates_of_affine_open c) (triple_invariant_algebra_map _).symm (ternary_expression_algebra_map _).symm
    ((_root_.map_ne_zero _).2 ht) h_le_2560 hmem
    (fun P => by simpa only [triple_invariant_algebra_map, ternary_expression_algebra_map] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (triple_invariant_algebra_map _), fun c => (key.2.2 c).trans (ternary_expression_algebra_map _)⟩

theorem hypersurface_presentation_map_1 {x' : s.σ.ChartCoefficientIndex → X.exists_seq_lift_with_algebraic_extension}
    (hx : ValuativeRankOneBounds.PolynomialValueReconstruction x' (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1)))
    (hG : ∀ c, ValuativeRankOneBounds.exists_local_hypersurface_presentation x' c = (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
    (hcx : ∀ c, s.σ.x_coord (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
      (ValuativeRankOneBounds.exists_local_hypersurface_presentation x') (ValuativeRankOneBounds.section_polynomial x') c = algebraMap X.K X.L (C.x_coord c))
    (h_mem_2362 : ∀ c, s.σ.affine_y (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1))
      (ValuativeRankOneBounds.exists_local_hypersurface_presentation x') (ValuativeRankOneBounds.section_polynomial x') c = algebraMap X.K X.L (C.affine_y c))
    {u : s.σ.FilteredRationalSection} {w : X.K} {Nf : X.F[X][Y]} (h_le_634 : ValuativeRankOneBounds.section_polynomial x' u = Nf.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))
    (hN : X.ReducedPolynomialRepresentative (C.x_coord s.σ.subfield_degree_condition_holds_1) (C.affine_y s.σ.subfield_degree_condition_holds_1) (C.G s.σ.subfield_degree_condition_holds_1) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : ValuativeRankOneBounds.auxiliary_variable_polynomial_transform x' c u = M.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) :
    aevalAeval (C.x_coord c) (C.affine_y c) M * rat_func_derivation X.F X.x (C.x_coord c) ^ s.σ.wt u =
      w * C.regular_away_from_pole_criterion c ^ (s.σ.wt u * s.σ.eight_times_genus_sub_one) := by
  have hns : s.σ.section_value (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1))
      (algebraMap X.K X.L (C.affine_y s.σ.subfield_degree_condition_holds_1)) (ValuativeRankOneBounds.exists_local_hypersurface_presentation x') (ValuativeRankOneBounds.section_polynomial x') u =
      algebraMap X.K X.L w *
        rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [ValuativeRankOneBounds.section_value, ValuativeRankOneBounds.bivariate_polynomial_value]
    rw [h_le_634, hG]
    exact C.bivariate_eval_map _ hN
  have h := hx.filtered_section_mul_derivative c u
  rw [hns, hcx, h_mem_2362, hM, hG, derivative_map, map_aeval_aeval_1, map_aeval_aeval_1] at h
  have hx0 := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental
  have hξ := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L (C.transcendental_x_coord s.σ.subfield_degree_condition_holds_1)
  rw [rat_func_derivation_chain_rule hξ hx0 (algebraMap X.K X.L (C.x_coord c)),
    ← map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental (C.x_coord c)] at h
  have hδ : rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.x_coord s.σ.subfield_degree_condition_holds_1)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.mul_coordinate_derivation_eq_one s.σ.subfield_degree_condition_holds_1)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end LocalPolynomialData

end w_arith.scalar_extension_condition_1
