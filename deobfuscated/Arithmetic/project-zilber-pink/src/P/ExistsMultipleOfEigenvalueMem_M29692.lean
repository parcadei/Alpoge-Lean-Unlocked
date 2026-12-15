import P.LocalOrbitComparison_M85855

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.A
open IsHypersurfacePresentation hiding mk
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : RingExtensionWithParameters p W m} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {g g' G G' : transform_compatible n A}
theorem exists_ideal_point_of_union {ι : Type} [Fintype ι] (d : U.auxiliary_matrix_minor) {𝒪 : ι → Set (U.S →+* W)} (h : U.polynomial_ideal_point_set_condition {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.polynomial_ideal_point_set_condition (𝒪 i) := by
  by_contra! k
  simp only [RingExtensionWithParameters.polynomial_ideal_point_set_condition, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def chain_of_injective_reindexing (U : RingExtensionWithParameters p W m) {τ : Fin m → U.S} (h : ring_hom_condition_1 p (eval₂Hom U.j τ)) : RingExtensionWithParameters p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem mul_mem_finite_place_sum (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : exists_open_root_multiplicity_bound H μ (g * g') = exists_open_root_multiplicity_bound H μ g * exists_open_root_multiplicity_bound H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem transformed_is_unit_iff (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : differential_family_bound p H μ ⊤ G) (f : RingBifiltration H μ g) (u : IsUnit g.det) (f' : RingBifiltration H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (exists_open_root_multiplicity_bound H μ G) ↔ IsUnit (exists_open_root_multiplicity_bound H μ G') := by
  have k : ∀ {g g' : transform_compatible _ A}, RingBifiltration H μ g' → exists_open_root_multiplicity_bound H μ (g * g') = _ := fun f =>
    mul_mem_finite_place_sum fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : transform_compatible _ A}, RingBifiltration H μ g → IsUnit g.det → IsUnit (exists_open_root_multiplicity_bound H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, exists_open_root_multiplicity_bound, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (mul_mem_finite_place_sum fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [bounded_bilinear_relation_complexity, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : OrthogonalParitySystem e L} {b b' : OrthogonalParitySystem e L'} {c : OrthogonalParitySystem e L''}
  {α α' β β' : transform_compatible D.n ℚ} {U : weighted_degree e} {A : Type} [CommRing A] {y y' y'' : complex_coordinate_condition D.n ℝ} {k k' : transform_compatible D.n (EventuallyRingHom p)} {E E' : OrthogonalTripotentDecomposition e}
  {ξ : a.R →+* e.w.V} {coordinate_values : a'.R →+* e.w.V} {Γ : transform_compatible e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem connection_mul {x : a.R →+* A} {x' x'' s t} (h : BoundedLieFiltration a b x x' s) (k : BoundedLieFiltration b c x' x'' t) : BoundedLieFiltration a c x x'' (t * s) :=
  fun φ φ' d => finite_scale_index.SelfAdjointLieProjection.differential_transition_mul (h φ (.id _) d) (k _ φ' d)
theorem bounded_lie_filtration_inv {x : a.R →+* A} {x'} (h : BoundedLieFiltration a b x x' (g.1.map x)) : BoundedLieFiltration b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.map_inv_mul_eq_one (g := g) x) ▸ differential_transform_inverse (.of_mul_eq_one _ (X.map_mul_inv_eq_one x)) (h φ' φ d)
theorem hint (h : WeightedPullbackData D D (p ^ j) α) (q) : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α) := (cartier_of_period_data h).mono (by rw [Nat.cast_pow, norm_pow, valuation_eq_uniformizer_pow_2 prod_vars_is_homogeneous, one_pow, inv_one])
variable (D j) in
theorem exists_multiple_of_eigenvalue_mem [NeZero L] : ∃ k : transform_compatible D.n (ZMod L) → transform_compatible D.n (EventuallyRingHom p), ∀ α, WeightedPullbackData D D (p ^ j) α → ∃ s, matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) (k s) :=
  ⟨fun s => skew_adjoint_of_hermitian_contraction p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, matrix_congruent_of_equiv prod_vars_is_homogeneous ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem weight_orbit_conjugate (c : d.Coprime p) (h : WeightedPullbackData D D d β) (h' : WeightedPullbackData D D d β') : WeightReflectionOrbit e N α y → WeightReflectionOrbit e N (β' * α * β⁻¹) (trdeg_of_independent_coordinate_polynomials β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, h_loc_21239⟩ => ⟨_, _, _, τ, w, c.mul_left r1, weighted_pullback_comp h r2, weighted_pullback_comp h' add_le_mul_add_div,
    by rw [mul_pow_add_sq_le, action_iff_mul_action], polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, by rw [mul_assoc, ← mul_assoc β⁻¹, inv_mul_of_weighted_pullback h, one_mul, mul_assoc, h_loc_21239, mul_assoc]⟩
theorem coordinate_values_and_weight_orbit (t : IndicatorDecomposition e N a a' k α y ξ coordinate_values Γ) (u : a.power_series_evaluation_condition ξ y' E) (u' : a'.power_series_evaluation_condition coordinate_values y'' E') :
    ∃ β, y'' = trdeg_of_independent_coordinate_polynomials β y' ∧ IndicatorDecomposition e N a a' k β y' ξ coordinate_values Γ ∧ (WeightReflectionOrbit e N α y → WeightReflectionOrbit e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.affine_ratio_cover_compatibility v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.affine_ratio_cover_compatibility v').1 u'
  have s : trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ') (trdeg_of_independent_coordinate_polynomials α y) = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ' * α * (inv_height_bound_iff_mul_mem γ)⁻¹) (trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y) := by rw [action_iff_mul_action, X.inverse_pullback_action (exists_intertwining_congruence_element m), action_iff_mul_action]
  refine ⟨_, s, ⟨by simpa using weighted_pullback_comp (weighted_pullback_comp (exists_intertwining_congruence_element m') h) (exists_left_inverse_pullback (exists_intertwining_congruence_element m)), conjugate_period_lattice_trans ?_ cg, E, E', u, s ▸ u', ?_⟩,
    weight_orbit_conjugate (Nat.coprime_one_left p) (exists_intertwining_congruence_element m) (exists_intertwining_congruence_element m')⟩
  · have := conjugate_period_lattice_of_intertwining (fun q => (hint (p := p) h q).definable_matrix_mul_eq_one (cartier_operator_of_transform γ⁻¹)) (lift_congruent_one m' prod_vars_is_homogeneous)
    rw [one_mul] at this
    have := conjugate_period_lattice_trans this (valuation_relation_mul_left (hint h) (lift_congruent_one (inv_mem m) prod_vars_is_homogeneous))
    rwa [mul_one, ← local_matrix_map_mul, ← local_matrix_map_mul, ← matrix_mul_inv_and_inv_mul, ← mul_assoc] at this
  · refine X.eq_of_mul_intertwiner_eq (exists_intertwining_congruence_element m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← matrix_lift_mul_2, ← matrix_lift_mul_2, mul_assoc,
      inv_mul_of_weighted_pullback (exists_intertwining_congruence_element m), mul_one]
variable (κ : X.PrimeAdicLiftingHypotheses e) (exi_119 : 3 ∣ L)
include κ exi_119
theorem eq_of_coordinate_valuation_eq (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (t : IndicatorDecomposition e N a a' k α y ξ coordinate_values Γ) (t' : IndicatorDecomposition e N a a' k' α' y ξ coordinate_values Γ) (s : trdeg_of_independent_coordinate_polynomials α y = trdeg_of_independent_coordinate_polynomials α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds exi_119 u v
  obtain rfl := X.power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds exi_119 u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (prod_vars_is_homogeneous (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (not_countable_image_ball (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.map_matrix_ad Complex.ofRealHom y ▸ congrFun this i))
theorem evaluation_congruence (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.power_series_evaluation_condition ξ y E) (u' : a'.power_series_evaluation_condition coordinate_values (trdeg_of_independent_coordinate_polynomials α y) E')
    (t : IndicatorDecomposition e N b b' k α y (ξ.comp η) (coordinate_values.comp η') Γ) (cg : matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map coordinate_values * (Γ * g.1.map ξ)) :
    IndicatorDecomposition e N a a' k' α y ξ coordinate_values Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds l (X.power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o u) v
  obtain rfl := X.power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds l (X.power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.map_inv_mul_eq_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem weighted_pullback_comparison (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : WeightedPullbackData D D d β) (h' : WeightedPullbackData D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : WeightedPullbackData D D (p ^ j) α) (r' : WeightedPullbackData D D (p ^ j) (β' * α * β⁻¹)) (u : IndicatorDecomposition e N a a' k α' y ξ coordinate_values Γ) (cg : matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) k) {Γ'}
    (s : Γ' = g'.1.map coordinate_values * (Γ * g⁻¹.1.map ξ)) :
    IndicatorDecomposition e N b b' (skew_adjoint_of_hermitian_contraction p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (trdeg_of_independent_coordinate_polynomials β y) (ξ.comp η) (coordinate_values.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.polynomial_transform_eq_1 κ.binary_cubic_covariant_holds exi_119 o w
  obtain ⟨F', z', s'⟩ := X.polynomial_transform_eq_1 κ.binary_cubic_covariant_holds exi_119 o' w'
  have cg := conjugate_period_lattice_trans cg' (is_symm_congr cg)
  have exists_uniform_adjoint_residual_bound : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback h), mul_assoc]
  have c1 := X.pullback_matrix_congruence l h h' cg
  have c2 := X.pullback_matrix_congruence l h' h (valuation_condition_iff_cartier_1.2 fun q => cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 cg q) (norm_nonneg _) (pullback_factor_inv_mul k) (matrix_transform_mul_inverse r)
    (hint (exists_left_inverse_pullback k) q) (hint (exists_left_inverse_pullback r) q))
  simp only [← local_matrix_map_mul] at c1
  simp only [← local_matrix_map_mul, exists_uniform_adjoint_residual_bound] at c2
  refine ⟨X.exists_coprime_multiplier (mul_right_comm d _ d ▸ weighted_pullback_comp (weighted_pullback_comp h' k) (exists_left_inverse_pullback h)) (c.mul_left c) (fun q => (valuation_condition_iff_cartier_1.1 c1 q).cartier_of_sub (padic_inv_norm_le_of_dvd q _)
    (hint r' q)) fun q => (valuation_condition_iff_cartier_1.1 c2 q).cartier_of_sub (padic_inv_norm_le_of_dvd q _) (hint (exists_left_inverse_pullback r') q), c1, F, F', z, ?_, X.eq_of_mul_intertwiner_eq h ?_⟩
  · rwa [action_iff_mul_action, X.inverse_pullback_action h, action_iff_mul_action]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map coordinate_values), mul_assoc Γ, X.map_inv_mul_eq_one, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← matrix_lift_mul_2, ← matrix_lift_mul_2, mul_assoc, inv_mul_of_weighted_pullback h, mul_one]
omit exi_119
variable (ha : a ∈ e.𝒜 L)
include ha
theorem exists_power_series_evaluation (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (spe_100 : mv_polynomial_integrality) (mollify_support_and_fderiv : U.auxiliary_matrix_minor) {x : a.R →+* U.S} {w} (s : w ∈ U.FilteredRationalSection) (o : a.power_series_evaluation_condition ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.power_series_evaluation_condition (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := algebraic_relation_of_cofinite_specializations (exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients _) e1 e2 spe_100 U
  obtain ⟨i, (u : ε i = 1)⟩ := exists_independent_subfamily_span_eq h.1 (period_growth_of_prime U.pad.2.toIsHausdorff mollify_support_and_fderiv) (.id _)
  exact galois_power_series_condition ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (valuation_bound_of_derivation_stability s).symm) o
theorem map_frobenius_lift_mod_prime (P : comm_ring_condition p A) {ψ φ x G} (l : Lift p ψ) (l' : integral_matrix_polynomial_bound.Lift a φ) (h : transform_compatible_at e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.controlled_fiber_map_of_oscillation ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : transform_compatible _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (pow_le_restrict_scalars z (I := ⊥) o ((κ.projection_congruent_one ha (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv P) t.1 (X.matrix_lift_of_local_data t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem root_bound_unit_iff (c : d.Coprime p) (h : WeightedPullbackData D D d β) (x : a.R →+* U.S) {φ φ'} (l : integral_matrix_polynomial_bound.Lift a φ) (l' : integral_matrix_polynomial_bound.Lift b φ') :
    IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : comm_ring_condition p a.R := ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩
  have k : ∀ G : transform_compatible _ U.S, IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) ↔ IsUnit (exists_open_root_multiplicity_bound e.H e.μ (G.map (mk (differential_lie_comparison_reindex p U.S)))) := fun G => by
    rw [polynomial_expression_map]; exact ⟨(·.map _), abs_val_eq_one_of_valuation_eq_one (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.exists_compatible_transform ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.exists_compatible_transform hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (differential_lie_comparison_reindex p U.S)).comp x)) (κ.map_mem_compatible_locus ha P l hb c h o u u')
  simp only [Matrix.map_mul, map_frobenius_lift_mod_prime κ ha P l l u ad_sq_sub_two_i_smul_ad_eq_zero, map_frobenius_lift_mod_prime κ hb P l l' u' ad_sq_sub_two_i_smul_ad_eq_zero] at t
  obtain ⟨s, as, v⟩ := (MonotoneOrbitBounds.affine_relations_of_lift e ha l).wn
  rw [k, k]
  exact transformed_is_unit_iff (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) ad_sq_sub_two_i_smul_ad_eq_zero ⟨_, map_aeval_matrix as ((mk _).comp x), (congrArg (·.map ((mk (differential_lie_comparison_reindex p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [map_canonical_polynomial]))⟩ (induced_homology_map (X.bifiltration_of_over o) ((mk _).comp x)) (analytic_at_det_of_entries (map_aeval_matrix (X.valuation_transform_of_over o) _))
    (induced_homology_map (X.bifiltration_of_over o) (((mk _).comp x).comp φ)) (analytic_at_det_of_entries (map_aeval_matrix (X.valuation_transform_of_over o) _)) t
theorem ext (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : weighted_degree e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), SurjectiveParabolicLieEndomorphism U T π ∧ T.auxiliary_matrix_minor ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ U.S η w.1 ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (ring_hom_condition κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, mollify_support_and_fderiv, rfl⟩ := power_series_map_of_derivations (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, mollify_support_and_fderiv, congrArg π.comp k, rfl, rfl⟩
theorem bounded_filtration_map_1 (x : a.R →+* U.S) : BoundedLieFiltration a b x (x.comp η) (g.1.map x) :=
  (MonotoneOrbitBounds.exists_lift_of_mem e ha).elim fun _ l => bounded_lie_filtration_of_prime_base_change (MonotoneOrbitBounds.affine_relations_of_lift e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (spe_100 : mv_polynomial_integrality) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : transform_compatible e.s.N U.S}
omit κ ha hb in
theorem local_number_field_estimate (z : U.S →+* A) (s : transform_compatible _ a'.R) (u : transform_compatible e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' spe_100 exi_119
theorem power_series_eval_of_extension [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (mollify_support_and_fderiv : U.auxiliary_matrix_minor) (fa : IsQuasiperiodicLift b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.power_series_evaluation_condition (z.comp x) y E) ∧ ∃ y E, a'.power_series_evaluation_condition (z.comp x') y E) :
    ∃ τ, ∃ h : ring_hom_condition_1 p (eval₂Hom U.j τ), ∃ k', IsQuasiperiodicLift a N a' k' (chain_of_injective_reindexing U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := exists_multiple_of_eigenvalue_mem (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := MonotoneOrbitBounds.exists_lift_of_mem e hb
  obtain ⟨i, exi_145⟩ := exists_ideal_point_of_union mollify_support_and_fderiv (𝒪 := fun i => {z | ∃ α y, WeightReflectionOrbit e N α y ∧ IndicatorDecomposition e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.exi_145.mono fun z s ⟨α, y, permuted_coordinate_valuation_gap, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (valuation_bound_of_derivation_stability s)
    obtain ⟨α, rfl, t, h_loc_7335⟩ := coordinate_values_and_weight_orbit t (X.power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o u) (X.power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, h_loc_7335 permuted_coordinate_valuation_gap, evaluation_congruence κ exi_119 o o' l u u' t cg (local_number_field_estimate _ _ _)⟩)
  exact ⟨_, ring_hom_condition_eval κ ha ha X.over_refl spe_100 fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (root_bound_unit_iff κ ha hb o (Nat.coprime_one_left p) orbit_approximation_even_scale x l lb).2 (fa.nb.2 ψ lb)⟩, exi_145,
    connection_mul (connection_mul (bounded_filtration_map_1 κ ha hb o x) fa.fl) (bounded_lie_filtration_inv (bounded_filtration_map_1 κ ha' hb' o' x'))⟩
theorem weighted_pullback_conjugation (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : WeightedPullbackData D D d β) (h' : WeightedPullbackData D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : WeightedPullbackData D D (p ^ j) α) (r' : WeightedPullbackData D D (p ^ j) (β' * α * β⁻¹)) (fa : IsQuasiperiodicLift a N a' k U x x' G) (cg : matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) k) :
    ∃ τ, ∃ h : ring_hom_condition_1 p (eval₂Hom U.j τ), IsQuasiperiodicLift b N b' (skew_adjoint_of_hermitian_contraction p (β' * α * β⁻¹)) (chain_of_injective_reindexing U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  refine ⟨_, ring_hom_condition_eval κ ha hb o spe_100 fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (root_bound_unit_iff κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.exi_145.mono fun z _ ⟨_, _, permuted_coordinate_valuation_gap, u⟩ => ⟨_, _, weight_orbit_conjugate c h h' permuted_coordinate_valuation_gap, weighted_pullback_comparison κ exi_119 c l h h' o o' r r' u cg (local_number_field_estimate _ _ _)⟩,
    connection_mul (connection_mul (bounded_lie_filtration_inv (bounded_filtration_map_1 κ ha hb o x)) fa.fl) (bounded_filtration_map_1 κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.polynomial_transform_eq_1 κ.binary_cubic_covariant_holds exi_119 o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' spe_100 exi_119

theorem scale_dominates_trace_sum_mul (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (spe_100 : mv_polynomial_integrality) (exists_generators_and_derivations : exists_compatible_level_operators) (ring_condition_of_adic_hypotheses : valuation_polynomial_condition_4) : complexity_derivative_condition :=
  (((exists_adic_lifting_threshold exists_bounded_degree_coefficients).eve_100 (Q := fun {D _ _ _} _ => finite_scale_index.E.UnitRatioConditions D) (determinant_equations_of_extension fun D _ _ _ e s _ => (exists_generators_and_derivations D _ s e.exi_138).1)).eve_100 ring_condition_of_adic_hypotheses).mono
    fun {D _ p _} e ⟨⟨κ, not_countable_image_ball⟩, ring_condition_of_adic_hypotheses⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_loc_14641, h'⟩ r r'
      M scaled_observable_family a ha a' ha' ξ coordinate_values E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ WeightedPullbackData D D d β ∧ WeightedPullbackData D D d β' :=
    ⟨_, cd.mul_left h_loc_14641, X.weighted_pullback_mul_1 h h'.1, mul_comm d' d ▸ X.weighted_pullback_mul_1 h' h.1⟩
  obtain ⟨L, extension_set_of_finset, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (scaled_observable_family.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← action_iff_mul_action, r, action_iff_mul_action] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, mul_inv_eq_one_of_weighted_pullback h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := local_orbit_comparison κ (ξ := z.comp x) hb ha scaled_observable_family cd h extension_set_of_finset l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := local_orbit_comparison κ (ξ := z.comp x') hb' ha' scaled_observable_family cd h' extension_set_of_finset l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, mollify_support_and_fderiv, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : weighted_degree e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      SurjectiveParabolicLieEndomorphism U T π ∧ T.auxiliary_matrix_minor ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, shifted_commutator_sandwich_eq_zero, rfl, rfl⟩ := ext κ m hb o eval_eq_zero_of_aeval_eq_zero_of_indep e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, mollify_support_and_fderiv, mul_106, rfl, rfl⟩ := ext κ m' hb' o' eval_eq_zero_of_aeval_eq_zero_of_indep e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, mollify_support_and_fderiv, congrArg π.comp shifted_commutator_sandwich_eq_zero.symm, mul_106.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.FilteredRationalSection := (hm.sec_103 w).symm.trans s
  have fa := (ring_condition_of_adic_hypotheses M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change IndicatorDecomposition e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have exi_119 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.differential_square_estimate extension_set_of_finset))
  obtain ⟨_, exists_unique_adic_variable_lift, k, fa⟩ := power_series_eval_of_extension κ exi_119 m hb m' hb' spe_100 (dvd_mul_right _ _) o o' mollify_support_and_fderiv fa fun z j =>
    ⟨exists_power_series_evaluation κ m e1 e2 spe_100 mollify_support_and_fderiv s v z j, exists_power_series_evaluation κ m' e1 e2 spe_100 mollify_support_and_fderiv s v' z j⟩
  have t := evaluation_congruence κ exi_119 o o' (dvd_mul_right _ _) v v' t conjugate_period_lattice_refl (local_number_field_estimate (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (ring_condition_of_adic_hypotheses L extension_set_of_finset c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (valuation_bound_of_derivation_stability s)
  obtain ⟨_, e', t', -⟩ := coordinate_values_and_weight_orbit t' v v'
  obtain rfl := eq_of_coordinate_valuation_eq κ exi_119 not_countable_image_ball t t' e'
  obtain ⟨_, _, fa⟩ := weighted_pullback_conjugation κ exi_119 m ha m' ha' spe_100 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, weighted_pullback_comparison κ exi_119 cd l' h h' q q' r r' t conjugate_period_lattice_refl (local_number_field_estimate (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end finite_scale_index.period_coordinate_list.N
