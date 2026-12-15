import P.ArithmeticCompatibility_M11872
import P.MatrixBoundsOfEntrywiseApprox_M93594
import P.FormalPointLift_M42851

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.T
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration MonotoneOrbitBounds K A MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
open multivariate_polynomial_analytic_hypothesis (Ari_100 CommonFormallyEtaleHypersurfaceChart pairing_condition_of_abs_det_le)

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M M' B : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q Q' : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ} {F F' : OrthogonalTripotentDecomposition e}
  {a a' k k' : transform_compatible D.n (EventuallyRingHom p)} {α : transform_compatible D.n ℚ} {c c' : AnalyticLocalSection e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : transform_compatible e.s.N ℂ}
  {j Y : transform_compatible e.s.N e.w.V} {Z : complex_coordinate_condition e.s.N e.w.V} {z : complex_coordinate_condition e.s.N ℂ}
theorem exists_matrix_prime_smul {i : ℕ} (u : WeightedPullbackData D D (d * p ^ i) α) (cd : d.Coprime p) (m : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3) : WeightedPullbackData D D (p ^ i) α := by
  have k : ∀ α : transform_compatible D.n ℚ, (∃ A, pairing_condition_of_abs_det_le A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) → ∃ A, pairing_condition_of_abs_det_le A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => is_integral_adjoin_iff_monic_eval_eq_zero.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := weighted_pullback_self_iff.1 u
  exact weighted_pullback_self_iff.2 ⟨pow_pos prod_vars_is_homogeneous.pos i, h1, h2, h3, k α h4 fun _ => cartier_operator_and_inv m, k _ h5 fun q => inv_skew_adjoint_eq (p := p) u ▸ unit_condition_iff_cartier.1 m.2.2 q⟩
theorem mem_grid_of_level_three (l : 3 ∣ M) (m : a ∈ exists_subgroup_matrix_decomposition D p M) : a ∈ exists_subgroup_matrix_decomposition D p 3 := ⟨m.1, conjugate_lattice_of_inclusion l m.2.1, m.2.2⟩
theorem theta_ratio_invariant {v : multivariate_polynomial_analytic_hypothesis.Pad_200 p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : CommonFormallyEtaleHypersurfaceChart C v M n f) (g : γ ∈ D.norm_kronecker_eq_mul M) (m : y ∈ D.X) (i) :
    f (arithmeticAction_1 γ y) / C.θ 3 (arithmeticAction_1 γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (matrix_action_eq_arithmetic_action γ y ▸ (exists_intertwining_congruence_element g).2.1.2 y m)).2 ⟨γ, generated_le_of_subset l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem matrix_congruent_cancel (u : a ∈ exists_subgroup_matrix_decomposition D p M) (u' : a' ∈ exists_subgroup_matrix_decomposition D p M) (m : k ∈ exists_subgroup_matrix_decomposition D p 3) (m' : k' ∈ exists_subgroup_matrix_decomposition D p 3) {b} (i : b ∈ exists_subgroup_matrix_decomposition D p 3)
    (t : matrix_congruent_at_level M (b * (a * k)) (a' * k')) : matrix_congruent_at_level M b (k' * k⁻¹) := by
  have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 m.2.2) (conjugate_period_lattice_trans (is_symm_congr (valuation_relation_mul_left (fun _ => cartier_operator_and_inv i) (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv m) u.2.1)))
    (conjugate_period_lattice_trans t (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, mul_inv_of_mem_fiber h3 m.1, mul_one] at this
theorem exists_arithmetic_action_factorization (L : Ari_100 p M) (r : LieRepresentationData M k P y F) : LieRepresentationData M k P y' F' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y ∧ F' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), matrix_submodule_bound_combined⟩ := eq_trans_1 (equivalence_symm w) w'
    have i := mem_level_three_decomposition h3 (mul_mem_matrix_set (mem_grid_of_level_three L.2.1 u) m) (t2 ▸ mul_mem_matrix_set (mem_grid_of_level_three L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := exists_witness_of_equiv_pullbacks hk cd L.1 L.2.2 ⟨i.1, mul_inv_of_mem_fiber h3 m.1 ▸ matrix_congruent_cancel h3 u u' m m i (t2 ▸ conjugate_period_lattice_refl), i.2.2⟩
    exact ⟨γ, g, t1.trans (matrix_action_eq_arithmetic_action _ _), matrix_submodule_bound_combined⟩
  · have i := mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data (generated_le_of_subset L.2.1 g))
    exact ⟨m, _, mul_mem_matrix_set ⟨i.1, lift_congruent_one g prod_vars_is_homogeneous, i.2.2⟩ u, eq_trans_1 w (intermediate_field_of_inverse_eq_base (generated_le_of_subset L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem exists_bounded_germ_representative (L : Ari_100 p M) (r : LieRepresentationData M k P y F) (s : CompatibleValuationFamily P Q) (m0 : 0 < M') (com_124 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', LieRepresentationData M k Q y' F' ∧ integral_matrix_polynomial_bound.GermExpressionBound e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := compatible_valuation_family_symm h3 s
  obtain ⟨γ, g, sp, cg⟩ := local_pair_of_subgroup h3 (compatible_valuation_family_symm h3 s) (matrix_relation_of_eq t) (matrix_relation_of_eq w) i (mul_mem_matrix_set (mem_grid_of_level_three L.2.1 u) m) M' m0 com_124
  have i' := mul_mem_matrix_set (mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g)) i) (inv_mem_matrix_set h3 m)
  have q : skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * Q'.a * k⁻¹ * k = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * Q'.a := by rw [mul_assoc, inv_mul_of_mem_fiber h3 m.1, mul_one]
  have v := eq_limit_of_normalized_gap Q' (Nat.coprime_one_left p) (exists_intertwining_congruence_element g)
  rw [← q, matrix_action_eq_arithmetic_action] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, mul_inv_of_mem_fiber h3 m.1 ▸ matrix_congruent_cancel h3 one_mem_matrix_set u m m i' (by rw [one_mul, q]; exact conjugate_lattice_of_inclusion l cg), i'.2.2⟩,
    eq_trans_1 t v⟩, sp⟩
theorem exists_lie_data_of_compatible_valuations (L : Ari_100 p M) (r : LieRepresentationData M k P y F) (s : CompatibleValuationFamily P Q) : ∃ y' F', LieRepresentationData M k Q y' F' :=
  (exists_bounded_germ_representative h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem exists_transformed_factorization {i : ℕ} (l : 3 ∣ M) (r : LieRepresentationData M k P y F) (v : orbit_approximation (p ^ i) P Q) (r' : LieRepresentationData M k' Q y' F') :
    ∃ α ∈ finite_place_sum D i M (k' * k⁻¹), y' = trdeg_of_independent_coordinate_polynomials α y ∧ F' * intermediate_field_of_polynomial_hypotheses α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, (t1 : y' = _), (t2 : a' * k' = _), (matrix_submodule_bound_combined : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, shifted_commutator_sandwich_eq_zero, (s1 : _ = trdeg_of_independent_coordinate_polynomials β y), (s2 : _ = _ * (a * k)), (mul_vec_eq_zero_of_det_ne_zero : _ = F)⟩ := equivalence_symm w
  obtain ⟨α, mul_106, r1, r2, add_le_mul_add_div⟩ := v
  have q : skew_adjoint_of_hermitian_contraction p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, local_matrix_map_mul, local_matrix_map_mul, mul_assoc, mul_assoc]
  have i := mem_level_three_decomposition h3 (mul_mem_matrix_set (mem_grid_of_level_three l u) m) (q ▸ mul_mem_matrix_set (mem_grid_of_level_three l u') m')
  exact ⟨β' * α * β, ⟨exists_matrix_prime_smul (mul_right_comm d' _ d ▸ weighted_pullback_comp (weighted_pullback_comp ad_mul_vec_eq_inclusion_mul_ad_mul_projection mul_106) shifted_commutator_sandwich_eq_zero) (c'.mul_left c) i, matrix_congruent_cancel h3 u u' m m' i (q ▸ conjugate_period_lattice_refl)⟩,
    by rw [action_iff_mul_action, action_iff_mul_action, t1, r1, s1], by rw [matrix_lift_mul_2, matrix_lift_mul_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_submodule_bound_combined, add_le_mul_add_div, mul_vec_eq_zero_of_det_ne_zero]⟩
theorem exists_factor_of_etale_solution (l : 3 ∣ M) (r : LieRepresentationData M k P y F) (u : EtaleSolution P c x h) : ∃ F₀, c.power_series_evaluation_condition x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := exists_data_of_etale_solution u
  obtain ⟨γ, g, rfl, t⟩ := (exists_arithmetic_action_factorization h3 (k := 1) ⟨three_pos, dvd_rfl, curve_point_vanishing_of_fiber_hypotheses h3⟩ ⟨one_mem_matrix_set, _, mul_mem_matrix_set (mem_grid_of_level_three l v) m, by rwa [mul_one]⟩).1
    ⟨one_mem_matrix_set, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, evaluation_condition_mul_transform g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev elliptic_quotient_parameter (Z : complex_coordinate_condition e.s.N e.w.V) : complex_coordinate_condition e.s.N ℂ := e.w.V.subtype ∘ Z
theorem zero_free_translate_iff {s : HomogeneousMonomialCircuit} {F : DifferentialGeneratingSystem s D} {z} : ZeroFreePolydisc s (ex s.H (-z) * F) 0 y ↔ ZeroFreePolydisc s F z y := by rw [ZeroFreePolydisc, neg_zero, PairedRepresentationBounds.ex_zero_2, Matrix.one_mul, ZeroFreePolydisc]
theorem zero_free_of_left_mul (lx : zero_free_polydisc_criterion) {s : HomogeneousMonomialCircuit} {F : DifferentialGeneratingSystem s D} {q : transform_compatible s.s.N ℂ} (h : ZeroFreePolydisc s F 0 y) (a : Lie.ProductFieldAutomorphism s.H.L q) (f : RingBifiltration s.H s.μ q) :
    ZeroFreePolydisc s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem exists_transition_matrix (lx : zero_free_polydisc_criterion) {s : HomogeneousMonomialCircuit} {F F' : DifferentialGeneratingSystem s D} (h : ZeroFreePolydisc s F 0 y) (h' : ZeroFreePolydisc s F' 0 y) : ∃ q : transform_compatible s.s.N ℂ, RingBifiltration s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem zero_free_polydisc_of_evaluation (o : c.power_series_evaluation_condition x y F) : ZeroFreePolydisc e.toHomogeneousMonomialCircuit F 0 y :=
  ⟨mem_domain_of_admissible (integral_condition_of_series_eval o), by rw [neg_zero, PairedRepresentationBounds.ex_zero_2, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem zero_free_polydisc_iff_bifiltration (lx : zero_free_polydisc_criterion) (u : EtaleSolution P c x h) (q : g * h = κ) (t : Lie.ProductFieldAutomorphism e.H.L κ) : ZeroFreePolydisc e.toHomogeneousMonomialCircuit (g * P.E) 0 P.y ↔ RingBifiltration e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := exists_data_of_etale_solution u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := exists_transition_matrix lx (F' := κ * F) (zero_free_polydisc_of_evaluation o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [mul_right_cancel_of_evaluation o v]
  · obtain ⟨d, -, α, hk, (s : _ = trdeg_of_independent_coordinate_polynomials α y), -, (r : _ = h * F)⟩ := equivalence_symm w
    exact s ▸ (lx D _ _ _ (zero_free_of_left_mul lx (zero_free_polydisc_of_evaluation o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem bifiltration_transform_iff : RingBifiltration e.H e.μ (commuting_span_involution_bound e j) ↔ RingBifiltration e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => induced_homology_map f _⟩
theorem valuation_prime_pow_1 (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) valuation_aeval_le_height_pow)
theorem exists_common_annihilating_polynomial (s : WeightedIrreducibilityBounds e B z) : ∃ Z, z = elliptic_quotient_parameter e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z int_109 using fun i => (eval_eq_zero_iff_dvd (e := e.toLoc) (t := ⟨z i, (e.valuation_le_pow_of_mem_pow _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (analytic_composition_bound (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (valuation_prime_pow_1 B).ge)
  obtain rfl : z = elliptic_quotient_parameter e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (int_109 i)
  have := Matrix.map_injective Subtype.val_injective (((ad_cube_map e.w.V.subtype).symm.trans s.1).trans (map_zero (commuting_span_involution_bound e)).symm)
  rw [L.ad_smul_of_comm_ring, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ ad_sq_sub_two_i_smul_ad_eq_zero))⟩
theorem analytic_bound_of_valuation_estimates (t : ad e.H.L _ Z ^ 3 = 0) : WeightedIrreducibilityBounds e B (elliptic_quotient_parameter e ((p : e.w.V) ^ B • Z)) :=
  ⟨(ad_cube_map _).trans ((congrArg (commuting_span_involution_bound e) (cont_diff_at_transformed_operator t _)).trans (map_zero _)), fun i => (eval_eq_zero_iff_dvd.1 (dvd_mul_right _ (Z i))).trans_eq (valuation_prime_pow_1 B)⟩
theorem bounded_presentation_of_specialization {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    IsBoundedIndependentPresentation (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (exists_open_evaluation_neighborhood ev (ψ f))
variable (e) in
structure ProjectiveLatticeEmbedding : Prop extends AdicFiberLiftingHypotheses e where
  lx : zero_free_polydisc_criterion
  galois_valuation_estimate : ∀ {P Q : WittCoordinateLift e}, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P ∧ ∀ c x h c' x' h', EtaleSolution P c x h → EtaleSolution Q c' x' h' → IsUnit h → RingBifiltration e.H e.μ (h⁻¹ * h') → RankedValueSpace.Eq P Q
namespace ProjectiveLatticeEmbedding
variable (E : ProjectiveLatticeEmbedding e)
include E
theorem g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds e.H e.μ e.w.V := (E.K ⊤).g_of_lefschetz_and_symmetric_operators _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem complex_coordinate_components : BoundedMatrixComparison p (Ideal.span {(p : e.w.V)}) p := exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds E.v
theorem power_series_map_of_derivations {x'} (u : EtaleSolution P c x h) (v : EtaleSolution P c' x' h') : ∃ j, valuation_transform_condition e.H ⊤ j ∧ RingBifiltration e.H e.μ j ∧ h = h' * commuting_span_involution_bound e j := by
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := (E.hk P c _ _ u 1 one_mem_eventual_transform_1).2 _ _ _ ((val_151 P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, eventually_eq_of_equal_invariants, rfl⟩ := (growth_subalgebra.exists_unit_lifting_transform (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge derivation_coordinate_eq_sum
  exact ⟨j, (E.algebraic_adjoin_of_dimension_gap e.ι eventually_eq_of_equal_invariants).1, bifiltration_transform_iff.1 deriv_eq_sub_base_value, tensor_valuation_bound⟩
theorem zero_free_polydisc_iff_ring_bifiltration (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : valuation_transform_condition e.H ⊤ j) (u : EtaleSolution Q c x (h * commuting_span_involution_bound e j)) :
    ZeroFreePolydisc e.toHomogeneousMonomialCircuit (h⁻¹ * Q.E) (elliptic_quotient_parameter e Z) Q.y ↔ RingBifiltration e.H e.μ (ex e.H (-Z) * j) := by
  rw [← zero_free_translate_iff, ← Matrix.mul_assoc, ← bifiltration_transform_iff]
  exact zero_free_polydisc_iff_bifiltration E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.g_of_lefschetz_and_symmetric_operators.map_exp_sub_of_intertwines e.w.V.subtype (-Z)).symm) (map_aeval_matrix (siegel_arithmetic_action_mul (exists_det_one_parameters (Λ := ⊤) E.g_of_lefschetz_and_symmetric_operators (ad_neg_cube_eq_zero t) fun _ _ => trivial) a) _).1
theorem eq (n : rational_matrix_point_condition P Q) (l : AffineLieMorphism P h) (l' : AffineLieMorphism Q h) : RankedValueSpace.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (commuting_span_involution_bound e)
  refine (E.galois_valuation_estimate n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map f _) ((isUnit_iff_isUnit_det _).1 t)) (induced_homology_map f' _)
theorem affine_lie_morphism_of_torsion_fixed (t : ad e.H.L _ Z ^ 3 = 0) (l : AffineLieMorphism P h) (s : AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q) : AffineLieMorphism Q (h * ex e.H (elliptic_quotient_parameter e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := exists_compatible_etale_solution s.1
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := E.power_series_map_of_derivations v u
  have w := siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (eval_fixed_of_mem (y.algebraic_adjoin_of_dimension_gap E.v (E.K ⊤) (projective_chart_valuation_estimate v.1)).1)
  obtain rfl : g = h * commuting_span_involution_bound e (j * r * Y⁻¹) := by
    rw [← (E.commuting_span_inverse_identity (k := g) (projective_chart_valuation_estimate v.1) y).2, add_le_mul_add_div, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.g_of_lefschetz_and_symmetric_operators.map_exp_sub_of_intertwines]
  refine ⟨i.mul (map_aeval_matrix (exists_det_one_parameters (Λ := ⊤) E.g_of_lefschetz_and_symmetric_operators t fun _ _ => trivial) _).1.1, c', z', _,
    (siegel_arithmetic_action_mul (exists_det_one_parameters (Λ := ⊤) E.g_of_lefschetz_and_symmetric_operators (ad_neg_cube_eq_zero t) fun _ _ => trivial) w).1, (E.zero_free_polydisc_iff_ring_bifiltration t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (exists_double_option_extension E.g_of_lefschetz_and_symmetric_operators t), one_mul]
theorem lift_unique_of_jacobian (t : ad e.H.L _ Z ^ 3 = 0) (l : AffineLieMorphism P h) (s : AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q) (s' : AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q') : RankedValueSpace.Eq Q Q' :=
  E.eq (E.trans (E.galois_valuation_estimate s.1).1 s'.1) (E.affine_lie_morphism_of_torsion_fixed t l s) (E.affine_lie_morphism_of_torsion_fixed t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : valuation_transform_condition e.H ⊤ j) (f : RingBifiltration e.H e.μ j) (u : EtaleSolution P c x (h * commuting_span_involution_bound e j))
    (y : SelfAdjointLieProjection e.H (exi_103 c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : RingBifiltration e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q) ∧ ∀ Q, AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q → EtaleSolution Q c x' (h * commuting_span_involution_bound e (j * Y⁻¹)) := by
  have y : T e.toLoc (exi_103 c) x x' Y := ⟨p, weighted_irreducibility_of_prime_gt_three E.binary_cubic_covariant_holds, y⟩
  obtain ⟨Q, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 y.weight_lt_of_boundary_bound) (h * commuting_span_involution_bound e (j * Y⁻¹))
  have s : AlgebraicCoordinateData P h (elliptic_quotient_parameter e Z) Q := ⟨rational_matrix_condition_of_etale_solutions r (by rwa [map_mul, ← mul_assoc, (E.commuting_span_inverse_identity (projective_chart_valuation_estimate u.1) y).1]) v y,
    (E.zero_free_polydisc_iff_ring_bifiltration t i (siegel_arithmetic_action_mul a (eval_fixed_of_mem (y.algebraic_adjoin_of_dimension_gap E.v (E.K ⊤) (projective_chart_valuation_estimate u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => etale_solution_reindex_iff v (E.lift_unique_of_jacobian t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem exists_etale_chart_auxiliary (etale_multiplicity_eq_mul : substitution_valuation_extension_condition) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : Ari_100 p M) (u : EtaleSolution P c (constantCoeff.comp ψ) h)
    {i f₀} (co : integral_matrix_polynomial_bound.SmoothCoordinateFrame c i f₀) {n f} (exists_valuation_comparison_family : CommonFormallyEtaleHypersurfaceChart C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      CompatibleValuationFamily P Q → EtaleSolution Q c (ev.toRingHom.comp ψ) h' → LieRepresentationData M k Q y F → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.binary_cubic_covariant_holds
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, LieRepresentationData M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (exists_lie_data_of_compatible_valuations h3 L v (compatible_valuation_family_symm h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := exists_factor_of_etale_solution h3 L.2.1 r u
  obtain ⟨a, map_tensor_action_1, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (weighted_pullback_self L.1) (mem_domain_of_admissible (integral_condition_of_series_eval o)) ((trace_one_ne_zero_of_finite_extension y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.exists_invariant_of_bounded_degree map_tensor_action_1 u.1 (L.2.1.trans l) c1 orbit_approximation_even_scale v
  have mem_prime_ideal_iff_dvd : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ analytic_slice_decomposition.power_series_ideal σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), analytic_slice_decomposition.aeval_mem_submodule_pow]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨prod_vars_is_homogeneous, h3⟩ (projective_chart_valuation_estimate map_tensor_action_1) (projective_chart_valuation_estimate u.1) O.ul (analytic_slice_decomposition.adic_complete_mv_power_series E.v.2) ((mem_prime_ideal_iff_dvd _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (mem_prime_ideal_iff_dvd _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : IsBoundedIndependentPresentation ξ (constantCoeff.comp χ) := valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds (weighted_irreducibility_of_prime_gt_three h3).weight_lt_of_boundary_bound fun r => by simpa using (mem_prime_ideal_iff_dvd _).1 (x1 r))
  obtain ⟨i', f', homogeneous_coeff_of_weighted_homogeneous, -, fn⟩ := e.integral_matrix_bound_data.fn _ a map_tensor_action_1
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((etale_multiplicity_eq_mul D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.valuation_le_pow_of_mem_pow
    ⟨exists_valuation_comparison_family.1, exists_valuation_comparison_family.2.1, fun γ g => exists_valuation_comparison_family.2.2 γ (generated_le_of_subset l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := exists_bounded_germ_representative h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := exists_factor_of_etale_solution h3 L.2.1 r₂ v'
  obtain ⟨h_arg_12715, o₁, -⟩ := exists_factor_of_etale_solution h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (exists_arithmetic_action_factorization h3 L r₂).1 r₁
  obtain ⟨coordinate_values, h_arg_2362, s', n'⟩ := exists_independent_evaluation s (germ_expression_bound_transport sp)
  obtain ⟨h_arg_2120, s₂, -⟩ := O.on coordinate_values _ _ s'
  rw [trace_one_ne_zero_of_finite_extension] at s₂
  have n₂ := n'.bounded_correspondence_of_common_source ((n0.bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix).bounded_correspondence_of_common_source ((bounded_presentation_of_specialization χ ev).bounded_correspondence_of_common_source IsBoundedIndependentPresentation.exists_root_reflection_matrix))
  obtain rfl := E.inj map_tensor_action_1 u.1 O n₂ (integral_generator_mod_prime s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [theta_ratio_invariant L.2.1 exists_valuation_comparison_family g (mem_domain_of_admissible (integral_condition_of_series_eval o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (homogeneous_coeff_of_weighted_homogeneous _ _ _ s').1.2.1)]
end ProjectiveLatticeEmbedding

variable (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.valuation_reduction_principle) (lx : zero_free_polydisc_criterion)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx
theorem integer_matrix_certificate_spec : uniform_matrix_algebra_condition fun e _ => ProjectiveLatticeEmbedding e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := integral_prime_property_1 ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem exists_etale_chart_auxiliary (etale_multiplicity_eq_mul : substitution_valuation_extension_condition) : exists_bounded_signed_level_realization := fun D C g s => (integer_matrix_certificate_spec ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).exists_etale_chart_auxiliary etale_multiplicity_eq_mul L u co⟩
theorem localized_indicator_weight_sub_eq : signed_level_modular_matrix_condition := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := integer_matrix_certificate_spec ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => exists_arithmetic_action_factorization E.binary_cubic_covariant_holds L r, fun Q s _ => exists_lie_data_of_compatible_valuations E.binary_cubic_covariant_holds L r s,
    fun _ _ _ _ _ => exists_transformed_factorization E.binary_cubic_covariant_holds L.2.1 r⟩, fun P h affine_lie_morphism_of_torsion_fixed => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_mem_matrix_set, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id affine_lie_morphism_of_torsion_fixed
  have a : valuation_transform_condition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (zero_free_polydisc_iff_bifiltration lx (etale_solution_reindex_iff u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_aeval_matrix a _).1).2 (induced_homology_map f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_common_annihilating_polynomial s
  rw [pow_one]
  have t := cont_diff_at_transformed_operator t p
  obtain ⟨x', Y, -, y, -, f'⟩ := o097893 (E.K ⊤) (projective_chart_valuation_estimate u.1) E.complex_coordinate_components x (siegel_arithmetic_action_mul (exists_det_one_parameters E.g_of_lefschetz_and_symmetric_operators (ad_neg_cube_eq_zero t) fun _ _ => trivial) a) (dvd_entry_of_weight_lt f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.affine_lie_morphism_of_torsion_fixed t affine_lie_morphism_of_torsion_fixed s, fun _ => E.lift_unique_of_jacobian t affine_lie_morphism_of_torsion_fixed s⟩⟩

end finite_scale_index.PadicLieComparison.T
