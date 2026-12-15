import P.ZeroFreePolydiscIffRingBifiltration_M02054
import P.PolynomialBoundOfApproximation_M01189

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra.Q MvPowerSeries
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100 (pairing_condition_of_abs_det_le conjugate_period_lattice_refl is_symm_congr graded_matrix_ring)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
variable {D : IsHypersurfacePresentation} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : InvariantTensorStabilizer T} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}

theorem eval_chart_coordinate (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.map_zeta_ratio_inv_action i t x).trans (congrArg (· * _) (pow_one _))
theorem exists_finite_valuation_cover_2 (h : m.theta_family_condition V) (x : T.X) : ∃ t : ℂˣ, m.WittCoordinateLift V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.common_positive_degree.1.ne (by simpa using m.common_positive_degree.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [eval_chart_coordinate, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, eval_chart_coordinate, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 (K := ⊤) a _ (m.mem_submonoid_of_conjugate_period_lattice V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 a _ (b c).2))
theorem eval_smul_action (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [eval_chart_coordinate, eval_action, inv_inv]
theorem map_coordinate_eq_smul_inv_action (b : Int_100 s g Φ) (a : s.1 ∈ Alg_100) (i) : Φ (m.z i) = algebraMap Alg_100 _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := eq_of_agree_on_eigenvectors fun y => by
  rw [b, eval_smul_action, map_mul, AlgHom.commutes]; rfl
theorem mat_mul_mat_inv (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem weighted_pullback_inv (h : WeightedPullbackData D D d (o.mat g)) : WeightedPullbackData D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := exists_inverse_pullback h; left_inv_eq_right_inv b (mat_mul_mat_inv g) ▸ a
theorem group_matrix_is_endomorphism (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem fixes_residue_of_fixes_generators (h : s • g • x = x) : trdeg_of_independent_coordinate_polynomials (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← projection_smul_2 s, h]
section
variable (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem constant_coeff_inverse_and_algebraic (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ Alg_100 :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((eval_smul_action s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeff_mem_algebraic_numbers G c r _ 0)⟩
omit r z in
theorem coeff_fixed_of_action_fixed (f : differential_realization_compatibility C o m x σ) (n : C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) {Ψ} (a : AdmissibleSubobjectAction C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun _ : Unit => F
  obtain ⟨N, is_compatible_lie_extension, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A is_compatible_lie_extension q x x u n conjugate_period_lattice_refl
  obtain rfl := scalar_eq_one_of_eval_eq (t := t) fun i => by rw [← f.1, ← w _ (mem_span_of_mem_bounded l.le (m.mem_subgroup_space_of_mem_top i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (exists_ring_maps_with_nilpotent_images G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem exists_map_of_cone_preserving (fn : galois_level_hom_compatibility) (valuation_unit_criterion : div_prime_mem_of_fixed) (independent_solution_set_condition : valuation_one_subgroup_domain_condition) (is : Is o 1 C 3 m) (G : PairedRepresentationBounds m V p) (B : monodromy_comparison_condition m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, section_coordinate_condition V 1 σ → differential_realization_compatibility C o m x σ ∧ ∃ u, C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1) : ThetaOrbitSeparation m V p Φ τ :=
  fun i j b => valuation_unit_criterion V p _ G.1 (valuation_prime_lt_one_1 G) (coeff_mem_algebraic_numbers G B.exists_maximal_ideal_of_valuation.1 B.exists_maximal_ideal_of_valuation.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := independent_solution_set_condition D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (scaled_filtration_compatibility_self fn G.1 n (group_matrix_is_endomorphism g) (fixes_residue_of_fixes_generators B.pb.2) u1)
  obtain ⟨q, al⟩ := constant_coeff_inverse_and_algebraic G B.exists_maximal_ideal_of_valuation.1 B.exists_maximal_ideal_of_valuation.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (coeff_fixed_of_action_fixed G B.exists_maximal_ideal_of_valuation.1 f n a (k _) 0)
  rw [map_coordinate_eq_smul_inv_action B.pb.1 al, map_coordinate_eq_smul_inv_action B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, definable_forall, coeff_C_mul, map_mul, hs,
    coeff_fixed_of_action_fixed G B.exists_maximal_ideal_of_valuation.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem exists_bounded_integral_realization (fn : galois_level_hom_compatibility) (m0 : fib_100.integer_exponent_data) (is : Is o 1 C 3 m) (hp : p.Prime) (v : PadicComplexValuation p) (projection_eq_of_bracket_eq_zero : p ≠ 3) (f : differential_realization_compatibility C o m x σ)
    (n : C.GaloisLevelCompatibility σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1) {δ θ a : T.G} {i B} (h : WeightedPullbackData D D (p ^ i) (o.mat δ))
    (h' : WeightedPullbackData D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - pairing_condition_of_abs_det_le (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • pairing_condition_of_abs_det_le B) (l : a ∈ m.Γ ⊓ exists_alg_equiv_of_fixed_values θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (projection_mem_domain (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, transcendence_basis_specialization_step, rfl⟩ := fn D D C C σ _ _ _ y u w (group_matrix_is_endomorphism (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (mem_level_group_iff is).1 l.1
  obtain ⟨γ', r, e'⟩ := (mem_level_group_iff is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := cartier_of_prime_power_pullback (weighted_pullback_inv h)
  obtain ⟨A₂, a₂⟩ := cartier_of_prime_power_pullback h
  obtain ⟨T₁, t₁⟩ := cartier_of_prime_power_pullback h'
  obtain ⟨T₂, t₂⟩ := cartier_of_prime_power_pullback (weighted_pullback_inv h')
  obtain ⟨G, q, lift_compatibility_of_intertwining⟩ := recursive_weight_bound (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 projection_eq_of_bracket_eq_zero.symm) transcendence_basis_specialization_step (cyclotomic_exponents_compatible n) (cyclotomic_exponents_compatible n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [fib_100.int_102.coordinate_map_mul_vec, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [fib_100.int_102.coordinate_map_mul_vec, a₂, ← exists_commuting_isometry_fixing_base e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (mat_mul_mat_inv _) t₁ t₂ c b (by
      have := equiv_mul_both (tuple_closure_of_weighted_pullback (weighted_pullback_inv h)) (tuple_closure_of_weighted_pullback h) (equivalent_of_conjugate_lattices (exists_entry_sub_one_eq_mul r))
      rw [← e', det_bound_one, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_of_conjugate_lattice (q ▸ homogenize_mul_2 (homogenize_mul_2 (group_matrix_is_endomorphism _) (homogenize_mul_2 (group_matrix_is_endomorphism _) (group_matrix_is_endomorphism _))) hb) lift_compatibility_of_intertwining) lift_compatibility_of_intertwining
  obtain ⟨g, r₁, e₁⟩ := exists_group_matrix_lift is r'
  have y : trdeg_of_independent_coordinate_polynomials β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← action_iff_mul_action, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, action_iff_mul_action, fixes_residue_of_fixes_generators fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (mem_level_group_iff is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.GaloisLevelCompatibility σ _ (trdeg_of_independent_coordinate_polynomials β (o.pr x)) w from n') conjugate_period_lattice_refl
  exact ⟨t, fun j => by rw [← mv _ (m.mem_subgroup_space_of_mem_top j), a.2.1, eval_chart_coordinate, ← T.eval_smul_transform g (m.z j) (θ • (δ⁻¹ * _) • x), m.mem_subgroup_space_of_mem_top j g r₁]⟩
theorem valued_subfield_condition_holds : multivariate_valuation_of_extension := by
  intro _ m0 fn t1 differential_system_pairing valuation_condition_of_analytic_hypotheses parabolic_conjugation_integrality inj polynomial_relation_of_integral tan integer_ring_criterion_of_saturation _ ideal_condition_of_analytic_extension list_condition_of_valuation bounded_relation_complexity_of_section_coordinate isolate_weight_component valuation_unit_criterion valuation_restriction_of_extension_hypotheses tor independent_solution_set_condition coordinate_bound_of_growth trace_mul_nilpotent_eq_zero partial_derivative_relations local_condition_of_not_dvd eta_100 polynomial_valuation_of_analytic rc D C 𝔱 one
  obtain ⟨ρ⟩ := polynomial_relation_of_integral D 𝔱 one
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing C
  obtain ⟨x, base_bound_of_witness, r, h1, h2⟩ := exists_lift_of_base_point inj integer_ring_criterion_of_saturation list_condition_of_valuation bounded_relation_complexity_of_section_coordinate tor local_condition_of_not_dvd eta_100 one ρ is
  obtain ⟨N, theta_conjugation_inverse_matrix, hN⟩ := exists_algebraic_dual_coordinates ρ.e ρ.alg
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and h2 (analytic_parametrization_and (rc D C 𝔱 one).2 (polynomial_valuation_of_analytic D 𝔱 one))) (analytic_parametrization_of_finite_data (valuation_condition_and (valuation_condition_and h1 (valuation_condition_and coefficient_ring_away_from_three
    (eventual_integrality_after_extension coordinate_bound_of_growth trace_mul_nilpotent_eq_zero is r (base_bound_of_witness ▸ (partial_derivative_relations D _ 𝔱 one.1).1)).1)) (valuation_condition_and (eta_100 D C 3 T o m three_pos dvd_rfl is).2.1
      (eventually_ring_hom_forall fun i => eventually_ring_hom_forall fun b => valuation_condition_and (eventually_mem_of_is_algebraic (ρ.alg i b)) (eventually_mem_of_is_algebraic (theta_conjugation_inverse_matrix i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, exists_integral_commutator_expansion, exists_unique_adic_variable_lift⟩, rc, polynomial_valuation_of_analytic⟩, ⟨⟨G, cp, pt⟩, projection_eq_of_bracket_eq_zero, fx⟩, eta_100, poly_prime_of_valuation_test⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((evaluation_valuation_eq_one G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := valuation_relation_smul_unit c (t := (Units.mk0 _ z0)⁻¹) (by simp [(evaluation_valuation_eq_one G c).2])
  obtain ⟨s, Φ, B⟩ := exists_integral_commutator_expansion _ I τ c fun i => (eval_chart_coordinate _ x i).symm.subst (motive := (· ∈ Alg_100)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (eval_chart_coordinate _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (projection_smul_2 _ x) z
  have h_loc_6442 := (projection_smul_2 (Units.mk0 _ z0)⁻¹ x).trans base_bound_of_witness
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, section_coordinate_condition v.V 1 σ → C.GaloisLevelCompatibility σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1 := fun σ u F n M k =>
    is_symm_congr (conjugate_period_lattice_of_equiv k (by simpa only [det_bound_one, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, first_factor_relation_of_product⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y h_loc_6442
  obtain ⟨P, bounded_bilinear_relation_complexity, eg⟩ := isolate_weight_component T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := first_factor_relation_of_product δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (scalar_eq_one_of_eval_eq (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, exists_common_period_mod_ideal, q⟩ := polynomial_valuation_of_analytic u u' (2 * i + 1) wf (projective_chart_of_galois_compatibility t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := first_factor_relation_of_product θ exists_common_period_mod_ideal
  have al := (constant_coeff_inverse_and_algebraic G c B.exists_maximal_ideal_of_valuation.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (parabolic_conjugation_integrality T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := eta_100 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := eta_100 _ 0 (k.pow_left 2)
  have E := exists_unique_adic_variable_lift _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := valuation_condition_of_analytic_hypotheses T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (weighted_pullback_inv hθ) r)
    fun x => iff_of_true (exists_finite_valuation_cover_2 cp _) (exists_finite_valuation_cover_2 cp _)
  have compatible_lift_of_unit_eval := (ideal_condition_of_analytic_extension T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have dyadic_quadratic_valuation_bound := valuation_restriction_of_extension_hypotheses T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (exists_map_of_cone_preserving fn valuation_unit_criterion independent_solution_set_condition is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [base_bound_of_witness] at n; exact ⟨h_loc_6442.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' bounded_bilinear_relation_complexity, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using exists_compatible_valuation_family ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) compatible_lift_of_unit_eval hπ pb f₂ (fun j => compatible_lift_of_unit_eval _ (by
      obtain ⟨j', t⟩ := ratio_range_smul ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, eval_chart_coordinate, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.sum_smul_div_pow_mem.2 ⟨mem_span_of_mem_bounded (le θ hθ) (fixed_of_conjugate_fixed pb (m.mem_subgroup_space_of_mem_top j)), (m.sum_smul_div_pow_mem (A := ⊥)).1 ?_ |>.2⟩
      rw [map_coordinate_eq_smul_inv_action pb al]
      exact mul_mem (m.top_bound_le_subgroup_bound bot_le (m.derivation_variable_mem_supported this)) ((iso.1 _).1 (by rw [action_inv_apply]; exact m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart _ j)))))
    F (fx' σ F).1 fun a r => exists_bounded_integral_realization fn m0 is hp v projection_eq_of_bracket_eq_zero (fx' σ F) (h_loc_6442.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ exists_common_period_mod_ideal) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have cont_diff_at_smul_fderiv_apply : ∀ {X : transform_compatible D.n ℂ}, auxiliary_matrix_minor v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (mem_valuation_matrix_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := intermediate_field_of_polynomial_hypotheses (o.mat θ)) (g' := intermediate_field_of_polynomial_hypotheses (o.mat θ⁻¹)) (fun i a => (poly_prime_of_valuation_test i a).1) (cont_diff_at_smul_fderiv_apply ?_) (map_ad_intertwining (Rat.castHom ℂ) hθ.2.1.1) (by rw [← matrix_lift_mul_2, mat_mul_mat_inv, transform_single_one])
      (fun _ => mul_vec_eq_self_of_mem_fixed_space exists_common_period_mod_ideal (ρ.tor _)) e₂ (fun j => valuation_eigenvalue_sub_lt_one bounded_bilinear_relation_complexity (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) dyadic_quadratic_valuation_bound (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (poly_prime_of_valuation_test j b).2))
  · have t : o.mat θ - pairing_condition_of_abs_det_le (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((character_difference_bound (show ConjugatePeriodLattice (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact cyclotomic_exponents_compatible n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (auxiliary_matrix_minor.exi_106 ⟨_, zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp k _) (dependent_pair_germ_bound W), ((congrArg intermediate_field_of_polynomial_hypotheses t).trans (complexify_matrix_rat_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).reindex_bounded_family ?_
    rw [matrix_map_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [matrix_map_sub, transform_single_one, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
