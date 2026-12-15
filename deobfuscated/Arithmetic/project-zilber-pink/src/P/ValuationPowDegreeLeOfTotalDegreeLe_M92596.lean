import P.ExistsIntermediateFieldWithIndepGenera_M59316

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound.N
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.A finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open integral_matrix_polynomial_bound (PadicComplexValuation AnalyticLocalSection WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le Over SamePowerClasses SmoothCoordinateFrame)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalBoxApproximation C p} {d M : ℕ} {a b : AnalyticLocalSection e.v C e.s 3} {α β : transform_compatible D.n ℚ}
  {x : a.R →+* e.v.V} {k : transform_compatible e.s.N e.v.V} {y y' : complex_coordinate_condition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : transform_compatible e.s.N a.R}

variable (a) in
def section_coordinate_condition {B : Type} [CommRing B] (ι : a.R →+* B) (power_series_evaluation_condition : (B →+* e.v.V) → complex_coordinate_condition D.n ℝ → transform_compatible D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.norm_kronecker_eq_mul 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.power_series_evaluation_condition x y E → power_series_evaluation_condition (x.comp s) y (e.δ * pairing_condition_of_abs_det_le γ.1) → integral_matrix_polynomial_bound.DifferentialGeneratingSystem e.v C (e.δ * pairing_condition_of_abs_det_le γ.1) y
variable (e) in
def ValuationPullbackBounds : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ power_series_evaluation_condition g κ ε, SmoothCoordinateFrame a i f ∧
  integral_matrix_polynomial_bound.InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g κ ε i (weight_submonoid e) ∧ integral_matrix_polynomial_bound.coordinate_field_relation a a ι power_series_evaluation_condition g i f ∧ section_coordinate_condition a ι power_series_evaluation_condition g i f
theorem integral_quotient_mem_range {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem analytic_ideal_of_intertwining (o : (exi_103 a φ G).AffineRelationSystem p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : analytic_ideal_condition_1 a φ G x k :=
  ⟨1, h.1 ▸ self_adjoint_projection_replace (e.K.tendsto_of_flat_valuation_transfer o (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem even_height_decomposition {g : transform_compatible e.s.N ℂ} : (∃ g' ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), bounded_bilinear_relation_complexity p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ u ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : bounded_bilinear_relation_complexity p e.H e.μ ℂ = (p : ℂ) • e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ (Units.mk0 _ n)⁻¹ := by
    rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ (Units.mk0 _ n) * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : ModularDivisibilityData e) (cr : ValuationPullbackBounds e)
include t cr
theorem exists_double_option_extension : determinant_product_equations e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, power_series_evaluation_condition, g, κ, ε, co, homogeneous_triple_comparison, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := exists_primitive_torsion_action t m co homogeneous_triple_comparison cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (exi_103 a φ 0) _ η (local_condition_of_mem_1 m) translated_coordinate_estimate (weierstrass_invariants_and_torsion_mem m) h o
    ⟨theta_polynomial_criterion, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((analytic_ideal_of_intertwining o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (self_adjoint_projection_replace w _ _)).exists_prime_le_of_derivative_det_not_mem m' m lc.1.2 c (map_one_intertwine_iff.2 q)
theorem exists_valuation_adapted_coordinates : RingBifiltration e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, NumberFieldGenerationBounds a x k → ∀ φ, Lift p φ → IsUnit (x (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value a φ))) := by
  have ex := exists_double_option_extension t cr
  obtain ⟨i, f, B, _, ι, power_series_evaluation_condition, g, κ, ε, co, homogeneous_triple_comparison, cg, -⟩ := cr _ e.initial_evaluation.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := exists_primitive_torsion_action t e.initial_evaluation.1 co homogeneous_triple_comparison cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (linear_dependence_of_minpoly_degree_bound m').not_dvd_one
  have v := z.algebraic_adjoin_of_dimension_gap m'
  have i : PositiveTraceInvolution e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (exists_open_root_multiplicity_bound e.H e.μ (projective_residue_value a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (exists_linear_projection_eval_ne_zero m).elim fun φ l' => (transformed_is_unit_iff ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (exists_linear_projection_eval_ne_zero m').elim fun ψ l' => (transformed_is_unit_iff ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (predicate_iff_base_point i m w).2 ((predicate_iff_base_point i e.initial_evaluation.1 (z.map m' e.initial_evaluation.1 (Nat.coprime_one_left p) orbit_approximation_even_scale lc.1.2)).1
    fun φ l => (transformed_is_unit_iff ex m' e.initial_evaluation.1 (Nat.coprime_one_left p) orbit_approximation_even_scale lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (analytic_at_det_of_entries (map_aeval_matrix v.1 e.σ')), ← (u x k z).2]
    exact exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map v.2 _) (analytic_at_det_of_entries (map_aeval_matrix v.1 e.σ'))) (exists_leibniz_correction (induced_homology_map fl x) v.2)
  · rw [(automorphism_compatible_of_map_constants ex m' o.pad.2).lift_unique_of_jacobian m' ⟨o, 1, (linear_dependence_of_minpoly_degree_bound m').not_dvd_one, fun x k z _ => analytic_ideal_of_intertwining o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem valuation_pow_degree_le_of_total_degree_le (fl : RingBifiltration e.H e.μ (projective_residue_value a φ)) (h : a.power_series_evaluation_condition x y E) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, integral_matrix_polynomial_bound.DifferentialGeneratingSystem e.v C (e.δ * pairing_condition_of_abs_det_le γ.1) y ∧ integral_matrix_polynomial_bound.EtaleSolution a a p φ (projective_residue_value a φ) (e.δ * pairing_condition_of_abs_det_le γ.1) x y := by
  have ex := exists_double_option_extension t cr
  obtain ⟨i, f, B, _, ι, power_series_evaluation_condition, g, κ, ε, co, homogeneous_triple_comparison, cg, projective_realization_bound⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, determinant_product_equations_of_pos, c1⟩, o, -, z, -⟩ := exists_primitive_torsion_action t m co homogeneous_triple_comparison cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 valuation_eq_uniformizer_pow_2 theta_polynomial_criterion fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (germ_rigidity_of_local_constancy ex m ⟨(exists_valuation_adapted_coordinates t cr).1, t.exists_kernel_vector_or_bounded_multiplier.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) orbit_approximation_even_scale lc.1.2)).1 r).symm
  obtain rfl := ((automorphism_compatible_of_map_constants ex m l).pull m' m c lc.1 o.pad.2).lift_unique_of_jacobian m' ⟨o, 1, (linear_dependence_of_minpoly_degree_bound m').not_dvd_one, fun x k q _ => analytic_ideal_of_intertwining o (z x k q)⟩
  obtain ⟨-, mollify_support_and_fderiv, is_integrally_closed_mv_polynomial_fin, -, -, h_loc_10770⟩ := e.isi_100 p _ _ _ Fact.out (weierstrass_invariants_and_torsion_mem m)
  have weighted_polynomial_degree := (h_loc_10770 _ η _ ⟨theta_polynomial_criterion, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => integral_quotient_mem_range weighted_polynomial_degree v2 v1 (v3 z) (s1 ▸ (homogeneous_triple_comparison.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, weighted_polynomial_degree (by simp [hs])⟩, fun _ _ => weighted_polynomial_degree (by simp [hs])⟩, weighted_polynomial_degree (by simp [hs]),
    fun _ _ => weighted_polynomial_degree (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => weighted_polynomial_degree (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => weighted_polynomial_degree ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.power_series_evaluation_condition ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := exists_orthonormal_basis_of_pos_def homogeneous_triple_comparison h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show inv_height_bound_iff_mul_mem _ = _ * pairing_condition_of_abs_det_le _ from matrix_cast_mul_1 _ γ', inv_mul_cancel, factor_mul_inv, one_mul] at q
  obtain ⟨s', j⟩ := exists_bounded_integral_realization homogeneous_triple_comparison q
  obtain ⟨E', h₂⟩ := exists_series_evaluation_of_theta (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) factor_mul_inv).trans (one_mul _)).symm⟩).1.2.1.2 y (integral_condition_of_series_eval h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, projective_realization_bound s₀ φ x y E γ g1 s1 l (exists_intermediate_field_with_indep_generators co homogeneous_triple_comparison q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * projective_residue_value a φ i j := weighted_polynomial_degree (by simpa [Matrix.sum_apply, c'] using congrFun₂ determinant_product_equations_of_pos i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem exists_finite_span_of_integral_generators (components_eq_zero_of_eventually_vanish : polynomial_elimination_condition_13) (valuation_bound_weighted_family : lift_residue_array D e.δ) (fl : RingBifiltration e.H e.μ (projective_residue_value a φ)) (c : d.Coprime p) (u : WeightedPullbackData D D d α) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α e.c) E) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β', WeightedPullbackData D D d β' ∧ e.δ * pairing_condition_of_abs_det_le γ.1 * α = β' * e.δ ∧ integral_matrix_polynomial_bound.EtaleSolution a a p φ (projective_residue_value a φ) (e.δ * pairing_condition_of_abs_det_le γ.1) x (trdeg_of_independent_coordinate_polynomials α e.c) := by
  obtain ⟨k, o⟩ := definable_of_coordinate_preservation m c u h
  have o' : NumberFieldGenerationBounds a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, le_one_sub_inv_mul, E₁, E', o₁, o₂, q⟩ := t.mem_of_iterate_smul_relation a m x d α k c u o
  obtain ⟨r1, r2⟩ := germ_rigidity_of_local_constancy (exists_double_option_extension t cr) m ⟨(exists_valuation_adapted_coordinates t cr).1, t.exists_kernel_vector_or_bounded_multiplier.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', residue_measure_scale, h_loc_16831, q'⟩ := valuation_pow_degree_le_of_total_degree_le t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 h_loc_16831
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries (o'.algebraic_adjoin_of_dimension_gap m).1), lift_unique_of_jacobian m o₁ residue_measure_scale, ← complex_matrix_eq_int_cast, Matrix.mul_assoc, ← matrix_lift_mul_2] at q
  have tm : ∀ {α β}, lift_residue_array D α → lift_residue_array D β → lift_residue_array D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (components_eq_zero_of_eventually_vanish D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ h_loc_16831).2.1 (weighted_pullback_comp (exists_intertwining_congruence_element g₂) le_one_sub_inv_mul.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) factor_mul_inv).trans (one_mul _)).symm⟩).1 (tm ((components_eq_zero_of_eventually_vanish D C).1 _ g₂) a3) (tm valuation_bound_weighted_family ((components_eq_zero_of_eventually_vanish D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, inv_height_bound_iff_mul_mem γ₂ * α', one_mul d ▸ weighted_pullback_comp (exists_intertwining_congruence_element g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', residue_measure_scale, h_loc_16831, q'⟩
theorem exists_growth_model_of_invariance (ind : analytic_differentiability_condition_3) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    comm_ring_condition p R → Lie.ProductFieldAutomorphism e.H.L g → g.map x ∈ growth_subalgebra.G e.H ⊤ ⊤ → g.map x' ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), commuting_span_involution_bound e ((projective_residue_value a φ).map x) = (p : ℂ) • g := by
  have ex := exists_double_option_extension t cr
  obtain ⟨g, u, q⟩ := (automorphism_compatible_of_map_constants ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, commuting_span_involution_bound e ((projective_residue_value a φ).map x) = bounded_bilinear_relation_complexity p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [map_canonical_polynomial]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (linear_dependence_of_minpoly_degree_bound m).not_dvd_one
  have := (e.isi_100 p _ _ _ Fact.out (weierstrass_invariants_and_torsion_mem m)).2.1
  refine z x ▸ even_height_decomposition.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g theta_polynomial_criterion u.1 (even_height_decomposition.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.complex_coordinate_components ex m l
  have v := (local_condition_of_mem_1 m).projection_congruent_one Fact.out (deriv_eval_eq_sum_linear_coeff_mul_deriv (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => valuation_eq_uniformizer_pow_2 (isUnit_of_dvd_unit (v.2 i j) n))
  have r := analytic_at_det_of_entries (o.algebraic_adjoin_of_dimension_gap m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, le_one_sub_inv_mul, E, E', o₁, o₂, q⟩ := t.mem_of_iterate_smul_relation a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.split_frame_polynomial_bound _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ le_one_sub_inv_mul.1) le_one_sub_inv_mul.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * intermediate_field_of_polynomial_hypotheses β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, mul_right_cancel_of_evaluation o₁ q, ← mul_nonsing_inv_cancel_right k ((projective_residue_value a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem frobenius_scaling_of_pow_mem_subring (components_eq_zero_of_eventually_vanish : polynomial_elimination_condition_13) (valuation_bound_weighted_family : lift_residue_array D e.δ) (ind : analytic_differentiability_condition_3) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, comm_ring_condition p R → Lie.ProductFieldAutomorphism e.H.L g → g.map x ∈ growth_subalgebra.G e.H ⊤ ⊤ → g.map x' ∈ growth_subalgebra.G e.H ⊤ ⊤) :
    integral_matrix_polynomial_bound.QuadraticValuationEstimates e.v C e.s e.H e.𝒜 projective_residue_value e.c e.δ :=
  have ex := exists_double_option_extension t cr
  { linear_map_comp_zero := fun _ _ m _ => linear_map_comp_zero ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => symplectic_similitude_product_transport ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => linear_differential_operator_identity ex m m' w v o
    ord := fun _ m _ l f _ _ _ => valuation_pow_degree_le_of_total_degree_le t cr m l (weight_inequality_of_eventual_comparison.1 f)
    can := fun _ _ m _ _ _ _ l o h => analytic_growth_of_local_bounds ex m l o (det_weight_two_submatrix (e := e) ▸ h)
    exists_unique_power_series_lift := fun _ _ m _ _ => exists_unique_power_series_lift ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (definable_of_coordinate_preservation m c u o).elim fun _ z => det_weight_two_submatrix (e := e) ▸ (exists_valuation_adapted_coordinates t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    exists_finite_span_of_integral_generators := fun _ m _ _ _ _ _ l f => exists_finite_span_of_integral_generators t cr m l components_eq_zero_of_eventually_vanish valuation_bound_weighted_family (weight_inequality_of_eventual_comparison.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.norm_kronecker_eq_mul M a m
      obtain ⟨ψ, h⟩ := exists_conjugate_endomorphism j φ
      have l' := exists_compatible_lift j l h
      change ∃ g ∈ _, commuting_span_involution_bound e ((projective_residue_value a φ).map x) = _
      rw [(automorphism_compatible_of_map_constants ex m l).lift_unique_of_jacobian m ((automorphism_compatible_of_map_constants ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact exists_growth_model_of_invariance t cr m' l' (x := x.comp j.toRingHom) ind inc }

end finite_scale_index.observable_filtration_of_binary_height_bound.N
