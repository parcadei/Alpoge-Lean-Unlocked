import P.ExistsNsmulMemLatticeSpan_M11612

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)
open Ideal (mem_span_singleton)
open finite_scale_index.SelfAdjointLieProjection (differential_transition_mul)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem derivation_transport_linear_combination {n l m m' : ℕ} {H : WeightedLieBasis n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'}
    {x y g} {d : ι → DualDerivationBasis A} {u : A →+* B} {δ : DualDerivationBasis B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, differential_transform_compatible H a b (d i) x y g) : differential_transform_compatible H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → complex_coordinate_condition n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← map_matrix_ad, ← L.ad_smul_of_comm_ring, ← L.ad_sum_1]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : transform_compatible n A => c i • z.map u) (h i)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {L L' N : ℕ}
  {a a' c : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {κ κ' : transform_compatible D.n (EventuallyRingHom p)} {y y' : complex_coordinate_condition D.n ℝ} {U V : weighted_degree e} {γ : matrix_transformation_group D.n}
theorem identity_intertwining : int_102 D p 1 := ⟨1, Nat.coprime_one_left p, orbit_approximation_even_scale⟩
theorem section_comp_inclusion {z} (s : z ∈ U.FilteredRationalSection) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem subspace_weight_of_specializations (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) {x x' Γ} (h : U.polynomial_ideal_point_set_condition {z | ∃ α y, WeightReflectionOrbit e N α y ∧
    IndicatorDecomposition e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : subspace_weight e N a a' κ U.j x x' Γ :=
  fun i f k => (sum_range_double_even_odd p _ _ U (exists_nonarchimedean_approximation w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => dvd_of_embedding_dvd e.toLoc (by
    have := val_map_ring_hom (e.ι.comp z) U.j x x' Γ f
    rw [section_comp_inclusion s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem bounded_lie_filtration_comp (w : automorphic_norm_condition_1) (eval_sum_smul_basis : mv_polynomial_integrality) {x x' Γ} (h : BoundedLieFiltration a b x x' Γ) (k : comm_ring_condition p A) (u : U.S →+* A) :
    BoundedLieFiltration a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := eval_sum_smul_basis p _ _ U (exists_nonarchimedean_approximation w _)
  derivation_transport_linear_combination (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem ScaleDominates.pull {x π} (h : ScaleDominates a U x) (k : SurjectiveParabolicLieEndomorphism U V π) : ScaleDominates a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.sec_103 z).trans u)⟩
theorem IsQuasiperiodicLift.pull (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) {x x' Γ π} (F : IsQuasiperiodicLift a N a' κ U x x' Γ) (k : SurjectiveParabolicLieEndomorphism U V π) :
    IsQuasiperiodicLift a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (polynomial_expression_map π).symm⟩,
    ((sum_range_double_even_odd p _ _ U (exists_nonarchimedean_approximation w _)).2 V π k).1 _ F.exi_145, bounded_lie_filtration_comp w eval_sum_smul_basis F.fl V.pad π⟩
theorem indicator_decomposition_change_index {ξ coordinate_values Γ} (h : matrix_congruent_at_level L κ κ') (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) : IndicatorDecomposition e N a a' κ' α y ξ coordinate_values Γ := ⟨t.1, conjugate_period_lattice_trans t.2.1 h, t.2.2⟩
theorem IsQuasiperiodicLift.symplectic_similitude_restriction {x x' Γ} (F : IsQuasiperiodicLift a N a' κ U x x' Γ) (h : matrix_congruent_at_level L κ κ') : IsQuasiperiodicLift a N a' κ' U x x' Γ :=
  ⟨F.nb, F.exi_145.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, indicator_decomposition_change_index h t⟩, F.fl⟩
theorem exists_translated_indicator_decomposition {ξ coordinate_values Γ E} (k : ∀ q, CartierOperator q 1 κ) (t : IndicatorDecomposition e N a a' κ α y' ξ coordinate_values Γ) (o : a.power_series_evaluation_condition ξ y E) :
    ∃ γ ∈ D.norm_kronecker_eq_mul L, IndicatorDecomposition e N a a' κ (α * inv_height_bound_iff_mul_mem γ) y ξ coordinate_values Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ weighted_pullback_comp t1 (exists_intertwining_congruence_element g), ?_, _, F', o, by rwa [action_iff_mul_action, matrix_action_eq_arithmetic_action], by
    rw [matrix_lift_mul_2, complex_matrix_eq_int_cast, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [local_matrix_map_mul]
  exact conjugate_period_lattice_trans (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_of_transform γ) t2) (by simpa only [mul_one] using valuation_relation_mul_left k (lift_congruent_one g prod_vars_is_homogeneous))
theorem level_equiv_of_indicator_decomposition {ξ coordinate_values Γ} (l : 3 ∣ L) (k : κ ∈ exists_subgroup_matrix_decomposition D p 3) (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) : integral_matrix_polynomial_bound.Eqv p 3 α 1 :=
  eqv_of_affine_relation three_pos (conjugate_period_lattice_trans (conjugate_lattice_of_inclusion l t.2.1) (by rw [endpoint_order_one]; exact k.2.1))
theorem evaluation_congruence (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.power_series_evaluation_condition ζ y' E)
    (t : IndicatorDecomposition e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : IndicatorDecomposition e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := exists_intertwining_lift h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := evaluation_action k u
  rw [← trace_one_ne_zero_of_finite_extension y', ← s] at u'
  obtain ⟨_, r, q⟩ := exists_intertwining_lift h3 l o u'
  rw [trace_one_ne_zero_of_finite_extension] at r
  rw [power_series_evaluation_unique h3 l r v', transform_single_one, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem weighted_pullback_comparison (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.norm_kronecker_eq_mul 3) {η g ξ ζ Γ} (o : Over c a' η g (inv_height_bound_iff_mul_mem γ)) (t : IndicatorDecomposition e N a c κ α y ξ ζ Γ) :
    IndicatorDecomposition e N a a' (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * κ) (inv_height_bound_iff_mul_mem γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := exists_intertwining_lift h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ weighted_pullback_comp (exists_intertwining_congruence_element k) t1, by rw [local_matrix_map_mul]; exact valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ) t2, F, E, v, by rwa [action_iff_mul_action], by
    rw [matrix_lift_mul_2, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem integral_exponent_product_bound {s ν} (h : s ∈ measure_coordinate_condition e) : com_120 e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ _) (bounded_bilinear_relation_complexity p e.H e.μ _) (s * integral_exponent_matrix p e.H e.μ N ν e.W) := by
  rw [com_120, Matrix.map_mul, h.2, map_integral_exponent_matrix_1]
  obtain ⟨s, rfl⟩ := exists_diagonal_with_prescribed_norms h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def IntermediateFieldHeight : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, comm_ring_condition p A → Lift p φ →
  integral_matrix_polynomial_bound.Lift a ψ → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a ψ).map x))
theorem weighted_product_bound (ty : ranked_value_intermediate_field_condition) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) : IntermediateFieldHeight := predicate_modus_ponens (toE (toP ty)) <| predicate_modus_ponens arithmetic_analytic_parametrization_base_change <| determinant_equations_of_extension fun D C p _ e _ h3 _ arithmetic_analytic_parametrization_base_change _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((arithmetic_analytic_parametrization_base_change L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((arithmetic_analytic_parametrization_base_change L a m).2 ψ l').1 A _ _ _ _ (finite_scale_index.SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime prod_vars_is_homogeneous (by omega) pa) (finite_scale_index.SelfAdjointLieProjection.frobenius_lifts_congruent l l')).2 Y t).2.1
  refine is_unit_of_congruent pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← polynomial_expression_map, ← polynomial_expression_map, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (differential_lie_comparison_reindex p A)) = (1 : transform_compatible _ A).map (Ideal.Quotient.mk (differential_lie_comparison_reindex p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def prime_ideal_condition_27 : Prop := uniform_matrix_algebra_condition fun e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, IsQuasiperiodicLift a N a' κ U x x' Γ → FilteredCoefficientConditions a a' x x' Γ ∧
  ∀ φ, integral_matrix_polynomial_bound.Lift a' φ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a' φ).map x'))
theorem exists_homogeneous_theta_representation (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (h : IntermediateFieldHeight) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) (fb : ComplexMatrixHypotheses) (cn : integral_polynomial_condition_7) (cm : integral_evaluation_condition_1) (definable_coordinate_bounds : finite_family_index_3) : prime_ideal_condition_27 :=
  predicate_modus_ponens h <| predicate_modus_ponens arithmetic_analytic_parametrization_base_change <| predicate_modus_ponens (toE (toP fb)) <| predicate_modus_ponens (toE (toP cn)) <| predicate_modus_ponens (toE (toP cm)) <| predicate_modus_ponens definable_coordinate_bounds <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ cm _ cn _ fb _ arithmetic_analytic_parametrization_base_change _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := arithmetic_analytic_parametrization_base_change _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := arithmetic_analytic_parametrization_base_change _ a' m'
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_loc_15063 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.valuation_ring_endomorphism U (exists_nonarchimedean_approximation w _) h_le_7245
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, ite_102, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', lift_compatibility_of_intertwining, -⟩, level_subgroup_of_matrix_and_polynomial⟩ := fb _ _ _ h_loc_15063 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have exi_145 : U.polynomial_ideal_point_set_condition {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ RingBifiltration e.H e.μ (G'.map z)} := F.exi_145.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, spe_100, ⟨a1, a2, a3⟩, evr_100, blm_100, def_100⟩ := exists_indicator_witnesses definable_coordinate_bounds c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.valuation_ring_endomorphism (z.comp I.x) exists_uniform_valuation_bound_of_is_algebraic h_le_7245
    have v := ((c2 0 I).2 _ _ z Z exists_uniform_valuation_bound_of_is_algebraic h_le_7245 q).1 (bifiltration_of_compatible a1.1 a2 (ring_bifiltration_diagonal_1 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := def_100 _ ⟨_, l₁, map_eval_specialization lift_compatibility_of_intertwining v⟩
    have := comparison_trans (comparison_trans (a3 _ ⟨_, l₀, map_eval_specialization g1 v⟩) (integral_exponent_product_bound (N := N) (ν := ν) hr)) (relation_inv evr_100.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (loc_embedding_injective e.toLoc) spe_100] at this
    refine ⟨?_, bifiltration_of_compatible evr_100.1 blm_100 (ring_bifiltration_diagonal_1 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, exists_square_decomposition_of_quartic, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, lift_compatibility_of_intertwining⟩
    (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) U.pad.1 (level_subgroup_of_matrix_and_polynomial _ lift_compatibility_of_intertwining).1 fun i j r => dynamical_setting_of_local_bounds (exists_nonarchimedean_approximation w _) sum_range_double_even_odd exi_145 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, symmetric_shear_conjugation, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := comparison_trans (relation_inv u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => differential_transform_inverse u (ite_102 _)) g1 (relation_inv u g2) φ z _ _ pb l symmetric_shear_conjugation
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_loc_15063 (fun i => differential_transition_mul (differential_transform_inverse u (ite_102 _)) (F.fl _ _ _)) lift_compatibility_of_intertwining
      (comparison_trans (relation_inv u g2) (matrix_ext_of_eval_eq_1 (exists_nonarchimedean_approximation w _) sum_range_double_even_odd exi_145 fun _ _ o => o.1)) φ z _ _ pb l symmetric_shear_conjugation ((k₁ _ exists_square_decomposition_of_quartic).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (dyadic_weighted_fiber_estimate u')] at this
def prime_ideal_comparison_condition_1 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun a => padic_specialization_property e fun b => ∀ η g β, int_102 D p β → Over a b η g β → ring_hom_condition_1 p η
theorem prime_ideal_of_valuation_criterion (nb : mul_pair_matrix_eq_mul_single) (sp : number_field_valuation_criterion) : prime_ideal_comparison_condition_1 := predicate_modus_ponens nb <| predicate_modus_ponens sp <| determinant_equations_of_extension fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem ring_condition_of_adic_hypotheses (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_1) (zero_free_polydisc_iff_ring_bifiltration : subspace_weight_under_matrix_action) (f1 : prime_ideal_condition_27) (definable_coordinate_bounds : finite_family_index_3) (hc : valuation_polynomial_hypothesis_1) (exists_unique_adic_variable_lift : prime_ideal_comparison_condition_1) (up : multivariate_polynomial_valuation_condition_1) : valuation_polynomial_condition_4 :=
  predicate_modus_ponens arithmetic_analytic_parametrization_base_change <| predicate_modus_ponens zero_free_polydisc_iff_ring_bifiltration <| predicate_modus_ponens f1 <| predicate_modus_ponens definable_coordinate_bounds <| predicate_modus_ponens hc <| predicate_modus_ponens exists_unique_adic_variable_lift <| predicate_modus_ponens up <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ up _ exists_unique_adic_variable_lift _ hc _ ⟨E₀, definable_coordinate_bounds⟩ _ f1 _ zero_free_polydisc_iff_ring_bifiltration _ arithmetic_analytic_parametrization_base_change M scaled_observable_family a m a' m' N κ U x x' Γ F => by
  have P := subspace_weight_of_specializations w sum_range_double_even_odd F.exi_145
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M scaled_observable_family a m a' m' N κ U x x' Γ F).1, (f1 M scaled_observable_family a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M scaled_observable_family a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w sum_range_double_even_odd eval_sum_smul_basis,
    fun b combine_algebra_blocks c com_124 γ k η g η' g' o o' A _ z ζ coeff_add_2 specialize_integer_variables => ?_⟩
  · rw [← u, ← val_map_ring_hom, dynamical_setting_of_local_bounds (exists_nonarchimedean_approximation w _) sum_range_double_even_odd F.exi_145 (g := 0) fun v s ⟨α, y, o, t⟩ => loc_embedding_injective _ ((val_map_ring_hom (e.ι.comp v) _ _ _ _ f).trans (by
      rw [section_comp_inclusion s, h α y _ _ _ (exists_indicator_witnesses definable_coordinate_bounds scaled_observable_family m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_loc_24669, h4⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ U.S η prod_vars_is_homogeneous ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ (exists_unique_adic_variable_lift M scaled_observable_family c com_124 M scaled_observable_family a' m' η g 1 identity_intertwining o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ coeff_add_2 specialize_integer_variables
  have hm : SurjectiveParabolicLieEndomorphism U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w sum_range_double_even_odd eval_sum_smul_basis hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := arithmetic_analytic_parametrization_base_change _ c com_124
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_loc_24669, ?_⟩
  rw [← h_loc_24669] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, map_weighted_eval_sum_iff (dyadic_weighted_fiber_estimate g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.exi_145.mono fun s _ ⟨α, r, q, t⟩ => ⟨inv_height_bound_iff_mul_mem γ * α, r, weight_reflection_orbit_mul k q, ?_⟩, fun φ φ' d => differential_transition_mul (differential_transition_mul (F'.fl φ (.id _) d)
    (differential_transform_inverse u (bounded_lie_filtration_of_prime_base_change (k₀ _ l₀).1 o h1 y φ₀ _ d))) (bounded_lie_filtration_of_prime_base_change (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c com_124 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine weighted_pullback_comparison h3 l k o' (evaluation_congruence h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (dyadic_weighted_fiber_estimate u), Matrix.map_mul] at t

theorem translated_threshold_lie_estimate {d} (c : d.Coprime p) (h : WeightedPullbackData D D d β) (k : γ ∈ D.norm_kronecker_eq_mul 3) : WeightReflectionOrbit e 0 (inv_height_bound_iff_mul_mem γ) (trdeg_of_independent_coordinate_polynomials β D.y₀) :=
  ⟨d, β, inv_height_bound_iff_mul_mem γ * β, 1, 0, c, h, one_mul d ▸ weighted_pullback_comp (exists_intertwining_congruence_element k) h, rfl, ⟨⟨0, orbit_approximation_even_scale⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.ad_zero_2, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [transform_single_one, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, orbit_approximation_even_scale, zero_mem _,
    fun x _ => by rw [L.ad_zero_2, zero_mulVec], by simp⟩
theorem exists_ring_maps_with_nilpotent_images (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (exists_valuation_comparison_family : valuation_polynomial_condition_4) (on : number_field_mv_polynomial_condition) : weighted_residue_bound := predicate_modus_ponens exists_valuation_comparison_family <| predicate_modus_ponens on <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ on _ exists_valuation_comparison_family M scaled_observable_family a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine subspace_weight_of_specializations w sum_range_double_even_odd (F₁.exi_145.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (exists_valuation_comparison_family M scaled_observable_family a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_inclusion s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, def_101, -, -, -, cubic_threshold_le⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_translated_indicator_decomposition (fun _ => cartier_operator_and_inv k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [power_series_evaluation_unique h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨level_equiv_of_indicator_decomposition l k₁ t, M, scaled_observable_family, a, m, a₁, m₁, U, x, x₁, _, F₁.symplectic_similitude_restriction (is_symm_congr t2), z, s, indicator_decomposition_change_index (is_symm_congr t2) t⟩
    ⟨level_equiv_of_indicator_decomposition l k₂ t₂, M, scaled_observable_family, a, m, a₂, m₂, U, x, x₂, _, F₂.symplectic_similitude_restriction (is_symm_congr s2), z, s, indicator_decomposition_change_index (is_symm_congr s2) t₂⟩
    M scaled_observable_family a₁ m₁ M scaled_observable_family a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [action_iff_mul_action, height_action_comp def_101 cubic_threshold_le] at v₂
  refine ⟨inv_height_bound_iff_mul_mem γ, _, translated_threshold_lie_estimate cd hb' k, exists_intertwining_congruence_element k, ?_, E₁, E₂, height_action_comp def_101 cubic_threshold_le ▸ v₁, v₂, ?_⟩
  · have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 k₁.2.2) (conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ) (is_symm_congr t2)) (local_matrix_map_mul (p := p) (inv_height_bound_iff_mul_mem γ) α ▸ s2))
    rwa [mul_assoc, mul_inv_of_mem_fiber h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : OrthogonalTripotentDecomposition e => z * intermediate_field_of_polynomial_hypotheses α⁻¹) w₂
    simp only [matrix_lift_mul_2, Matrix.mul_assoc, pullback_factor_mul_inv t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end finite_scale_index.period_coordinate_list
