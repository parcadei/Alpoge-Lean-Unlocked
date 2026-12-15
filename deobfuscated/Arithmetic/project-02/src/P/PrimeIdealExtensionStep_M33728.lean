import P.CoordinateDerivativeOfSimpleRoot_M74323

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtensions
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuationRestriction_5
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

def residue_derivation_compatible (d : Derivation K L L) (x : L) (V : ValuationExtensionWithFrame L W) (δ : Derivation (ResidueField W) V.extended_coordinate_values V.extended_coordinate_values) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.dist_le_of_rare_residue_error (d y / d x) = δ (V.dist_le_of_rare_residue_error y)

theorem exists_compatible_residue_derivation {d : Derivation K L L} (hd : d ≠ 0) (h : TranslatedFrame K V.V x) :
    ∃ δ, δ (V.dist_le_of_rare_residue_error x) = 1 ∧ residue_derivation_compatible d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ exists_bounded_irreducible_cover W f) (e : b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f) : b' = b :=
  by_contra fun c => n (fiber_has_at_most_two_points ν hb hb' e.symm (Ne.symm c)).1

theorem valuation_le_one_and_ev_mem (hf : Transcendental K f) {P : PadicComplexValuation K L} (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = exists_column_choice_for_det_product W f U) (h : x ∈ exists_column_choice_for_det_product W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := mem_etale_factorization_iff.1 (log_height_le_of_local_bounds hf (uniform_section_frame_of_valuation W P) (e ▸ h))

theorem sub_algebra_map_ev_mem_and_valuation_lt_one (hf : Transcendental K f) (hr : f ∈ b.ring) {P : PadicComplexValuation K L} (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f)
    (h : x ∈ b.exists_column_choice_for_det_product f) : x - algebraMap K L (P.ev x) ∈ b.exists_column_choice_for_det_product f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := valuation_le_one_and_ev_mem hf e h
  have m := sub_mem h (approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) hr (algebra_map_mem_approximation h2))
  exact ⟨m, P.from_spec_eval_of_is_affine_open h1, general_position_valuation_estimate hf (uniform_section_frame_of_valuation W P) (uniform_frame_bounds_of_polynomial_identity b) e (e ▸ m) (valuation_lt_one_of_extension_1 (P.from_spec_eval_of_is_affine_open h1))⟩

theorem residue_approximation_of_unit (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (n : b ∉ ν.N) {P : PadicComplexValuation K L} (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f) {u : L}
    (hu : u ∈ b.exists_column_choice_for_det_product f) (o : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error u) = 1) (l : P.1 u < 1) (hx : x ∈ b.exists_column_choice_for_det_product f) (l' : P.1 x < 1) :
    x / u ∈ b.exists_column_choice_for_det_product f := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((H.h.exists_theta_mem_mul_with_smul_identity K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← valuation_le_iff_inv_mul_mem_comap, map_div₀, b'.1.residue_ne_zero_iff_valuation_eq_one.1 (uniformizer_properties o).1, div_one, valuation_le_iff_inv_mul_mem_comap]
    exact (mem_of_valuation_tests.1 (log_height_le_of_local_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b') hx)).1
  · rcases (valuation_le_one_and_ev_mem ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (valuation_le_one_and_ev_mem ν.tr h hx).1
    · obtain rfl := mul_106 P' h i
      exact valuation_div_uniformizer_le_one_of_lt_one_1 shifted_commutator_sandwich_eq_zero l'

variable {a : W} {G h p : K[X][Y]} (c : SmoothMonicPlaneFrame f z b a G h) {d : Derivation K L L}
include c ν

theorem valuation_le_one_of_mem_gen (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  valuation_le_iff_inv_mul_mem_comap.2 (log_height_le_of_local_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b) (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq (generated_pair_le_approximation_ring c.mem hy)))

theorem clear (hx : x ∈ b.exists_column_choice_for_det_product f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (mem_of_uniform_section_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem valuation_coordinate_derivative_eq_one (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (deriv_coordinate_ratio G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.uniform_test_bound K L W H.rat f ν.tr b.ring (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b f)).2.1
  have l := approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := sub_algebra_map_ev_mem_and_valuation_lt_one ν.tr c.exists_fraction_of_adjoin_eq e (l mem_approximation_ring)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := sub_algebra_map_ev_mem_and_valuation_lt_one ν.tr c.exists_fraction_of_adjoin_eq e (l c.mem)
  have m := (valuation_le_one_and_ev_mem ν.tr e (l c.mem)).2
  have o : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (z - algebraMap K L (P.ev z))) = 1 := by
    rw [residue_sub_algebra_map_eq (a := ⟨_, m⟩) (a' := 0) (weighted_log_prime_bound ν.tr c.on c.mem) (composite_valuation_lt_one_iff.1 unit_equation_ratio_height_le).2
      (by simpa using (uniformizer_properties c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (uniformizer_properties o).1 (i ▸ b.1.ad_mul_vec_eq_zero_map)
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := clear ν c (residue_approximation_of_unit ν c.on n e map_zeta_ratio_inv_action o determinant_product_equations_of_fintype f1 f2)
  exact residue_eq_of_cross_mul c.eqn _ (valuation_le_one_of_mem_gen ν c) s1 mul_vec_eq_zero_of_det_ne_zero (valuation_le_one_and_ev_mem ν.tr e (l mem_approximation_ring)).2 m s2 map_ring_bifiltration_exp_mul_exp unit_equation_ratio_height_le (by field_simp)

theorem aeval_bivariate_mem_valuation_ring (hV : V ∈ exists_bounded_irreducible_cover W f) (hp : p ∈ analytic_family_algebra W.toSubring) : aevalAeval f z p ∈ V.V :=
  weighted_log_prime_bound ν.tr hV (generated_pair_le_approximation_ring c.mem (aeval_aeval_mem_subring hp))

theorem derivation_aeval_aeval_1 (hV : V ∈ exists_bounded_irreducible_cover W f) {δ} (D : residue_derivation_compatible d x V δ) (hp : p ∈ analytic_family_algebra W.toSubring) :
    δ (V.dist_le_of_rare_residue_error (aevalAeval f z p)) = V.dist_le_of_rare_residue_error (aevalAeval f z (deriv_coordinate_ratio p)) * δ (V.dist_le_of_rare_residue_error f) +
      V.dist_le_of_rare_residue_error (aevalAeval f z (derivative p)) * δ (V.dist_le_of_rare_residue_error z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := D.2 z (weighted_log_prime_bound ν.tr hV c.mem)
  have m1 := aeval_bivariate_mem_valuation_ring ν c hV (derivative_ratio_coeff_mem hp)
  have dot_product_singleton_words := aeval_bivariate_mem_valuation_ring ν c hV (derivative_coeff_coeff_mem_subring hp)
  rw [← (D.2 _ (aeval_bivariate_mem_valuation_ring ν c hV hp)).2, ← f2, ← determinant_product_equations_of_fintype, ← V.reduce_prime_pow_mul m1 f1, ← V.reduce_prime_pow_mul dot_product_singleton_words map_zeta_ratio_inv_action,
    ← V.residue_reduction_add (mul_mem m1 f1) (mul_mem dot_product_singleton_words map_zeta_ratio_inv_action), value_direct_sum_ge_log_card, add_div, mul_div_assoc, mul_div_assoc]

theorem derivation_aeval_relation (hV : V ∈ exists_bounded_irreducible_cover W f) {δ} (D : residue_derivation_compatible d x V δ) : V.dist_le_of_rare_residue_error (aevalAeval f z (deriv_coordinate_ratio G)) * δ (V.dist_le_of_rare_residue_error f) +
    V.dist_le_of_rare_residue_error (aevalAeval f z (derivative G)) * δ (V.dist_le_of_rare_residue_error z) = 0 := by
  rw [← derivation_aeval_aeval_1 ν c hV D c.eqn.mem, coordinate_derivative_of_simple_root c.eqn, V.ad_mul_vec_eq_zero_map, map_zero]

variable (f z b) in
omit c ν in
def complex_coordinate_components (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.dist_le_of_rare_residue_error (aevalAeval f z p))

theorem coordinate_eq_zero_iff_valuation_lt_one (hp : p ∈ analytic_family_algebra W.toSubring) : complex_coordinate_components f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [complex_coordinate_components, b.2.ev_eq_zero_iff_valuation_lt_one (residue_value_le_one ν.tr c.exists_fraction_of_adjoin_eq (generated_pair_le_approximation_ring c.mem (aeval_aeval_mem_subring hp))), composite_valuation_lt_one_iff, and_iff_right (aeval_bivariate_mem_valuation_ring ν c c.on hp)]

theorem coordinate_ne_zero_iff_valuation_one (hp : p ∈ analytic_family_algebra W.toSubring) : complex_coordinate_components f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, coordinate_eq_zero_iff_valuation_lt_one ν c hp, not_lt, (valuation_le_one_of_mem_gen ν c _ (aeval_aeval_mem_subring hp)).ge_iff_eq]

theorem finsum_over_fiber_eq_base_add_ite (hd : d ≠ 0) (hb : b'.1 ∈ exists_bounded_irreducible_cover W f) (e : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f)
    (o : b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error z) = 1 ↔ σ ≠ 0) ∧
    complex_coordinate_components f z b (deriv_coordinate_ratio G) + complex_coordinate_components f z b (derivative G) * σ = 0 ∧ (complex_coordinate_components f z b (derivative G) = 0 →
      complex_coordinate_components f z b (deriv_coordinate_ratio (deriv_coordinate_ratio G)) + complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) * σ +
        σ * (complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) + complex_coordinate_components f z b (derivative (derivative G)) * σ) = 0 ∧
      (complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) + complex_coordinate_components f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := exists_compatible_residue_derivation hd hb
  have r := mem_of_equal_column_choice ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e c.exists_fraction_of_adjoin_eq
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (valuation_derivative_uniformizer_1 D.1 _ o).2, residue_sub_algebra_map hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (linear_map_bracket_condition δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.valuation_pow_degree_le_of_total_degree_le y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [neighborhood_condition_prod D.1 _ hy, u, Ne, b'.2.ev_eq_zero_iff_valuation_lt_one (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ analytic_family_algebra W.toSubring) := residue_value_le_one ν.tr r (generated_pair_le_approximation_ring c.mem (aeval_aeval_mem_subring hp))
  have h_loc_3365 {p} (hp : p ∈ analytic_family_algebra W.toSubring) : b'.2.ev (b'.1.dist_le_of_rare_residue_error (aevalAeval f z p)) = complex_coordinate_components f z b p :=
    (exists_open_evaluation_neighborhood ν.tr c.exists_fraction_of_adjoin_eq e (c.aeval_aeval_mem_generated_ring ν.tr hp)).symm
  have map_zeta_ratio_inv_action := le (residue_value_le_one ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ analytic_family_algebra W.toSubring) : b'.2.ev (δ (b'.1.dist_le_of_rare_residue_error (aevalAeval f z p))) =
      complex_coordinate_components f z b (deriv_coordinate_ratio p) + complex_coordinate_components f z b (derivative p) * b'.2.ev (δ (b'.1.dist_le_of_rare_residue_error z)) := by
    rw [derivation_aeval_aeval_1 ν c hb D hp, d1, mul_one, b'.2.ev_add (reg (derivative_ratio_coeff_mem hp)) (mul (reg (derivative_coeff_coeff_mem_subring hp)) map_zeta_ratio_inv_action),
      b'.2.ev_mul_congr (reg (derivative_coeff_coeff_mem_subring hp)) map_zeta_ratio_inv_action, h_loc_3365 (derivative_ratio_coeff_mem hp), h_loc_3365 (derivative_coeff_coeff_mem_subring hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.eval_eq_quadratic_remainder (by simp)
  have coordinate_variable := derivative_ratio_coeff_mem c.eqn.mem
  have directional_valuation := derivative_coeff_coeff_mem_subring c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.dist_le_of_rare_residue_error z)), one (composite_valuation_lt_one_iff.1 (general_position_valuation_estimate ν.tr (uniform_frame_bounds_of_polynomial_identity b) (uniform_frame_bounds_of_polynomial_identity b') e
    (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq c.mem) c.valuation_z_lt_one)).2, ?_, fun frame_residual => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, coordinate_derivative_of_simple_root c.eqn, b'.1.ad_mul_vec_eq_zero_map, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (derivation_aeval_relation ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.ev_add (le (reg coordinate_variable)) (b'.2.1.map_add_le (mul (reg directional_valuation) (le map_zeta_ratio_inv_action)) (mul map_zeta_ratio_inv_action (le (reg directional_valuation)))),
      b'.2.ev_add (mul (reg directional_valuation) (le map_zeta_ratio_inv_action)) (mul map_zeta_ratio_inv_action (le (reg directional_valuation))), b'.2.ev_mul_congr (reg directional_valuation) (le map_zeta_ratio_inv_action),
      b'.2.ev_mul_congr map_zeta_ratio_inv_action (le (reg directional_valuation)), h_loc_3365 directional_valuation, frame_residual, zero_mul, zero_add, ch coordinate_variable, ch directional_valuation, derivative_coordinate_ratio] at this
  · rwa [one ((b'.2.ev_eq_zero_iff_valuation_lt_one (reg directional_valuation)).1 ((h_loc_3365 directional_valuation).trans frame_residual)), ch directional_valuation]

theorem valuation_derivative_eq_one_1 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := finsum_over_fiber_eq_base_add_ite ν c hd c.on rfl o
  exact (coordinate_ne_zero_iff_valuation_one ν c (derivative_coeff_coeff_mem_subring c.eqn.mem)).1 fun e => (coordinate_ne_zero_iff_valuation_one ν c (derivative_ratio_coeff_mem c.eqn.mem)).2 (valuation_coordinate_derivative_eq_one ν c n) (by
    simpa [e] using k)

theorem second_derivative_component_ne_zero (o : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) (frame_residual : complex_coordinate_components f z b (derivative G) = 0) :
    complex_coordinate_components f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := exists_polynomial_quotients_and_remainder ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' shifted_commutator_sandwich_eq_zero mul_106 => by
    have k := mem_of_sub_scalar_valuation_lt_one mul_106
    have map_zeta_ratio_inv_action := residue_value_le_one ν.tr k c.mem
    have determinant_product_equations_of_fintype := residue_value_le_one ν.tr k m
    rw [b'.1.reduce_prime_pow_mul (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero (mul_mem m c.mem)) (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero c.mem),
      b'.1.reduce_prime_pow_mul (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero m) (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero c.mem), map_mul, map_mul]
    by_cases i : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(uniformizer_properties o).2.1, ← (uniformizer_properties c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (uniformizer_properties c.one).1)
          ((mul_le_of_le_one_left' determinant_product_equations_of_fintype).trans_lt (uniformizer_properties c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' determinant_product_equations_of_fintype map_zeta_ratio_inv_action)).trans_lt (c.two b' shifted_commutator_sandwich_eq_zero ne i).1
    · rw [c.unit' shifted_commutator_sandwich_eq_zero mul_106 i, mul_one, mul_one, b'.1.red_sub (weighted_log_prime_bound ν.tr shifted_commutator_sandwich_eq_zero c.mem) (one_mem _), b'.1.pow_succ_le_sup]
      exact c.unit b' shifted_commutator_sandwich_eq_zero mul_106 i
  have two : b.ring.valuation 2 = 1 := valuation_eq_one_iff_residue_unit.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.residue_reduction_add (one_mem _) (one_mem _), b.1.pow_succ_le_sup, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (coordinate_ne_zero_iff_valuation_one ν c (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring c.eqn.mem))).2 (valuation_of_quadratic_relation c.eqn _ (valuation_le_one_of_mem_gen ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.valuation_z_lt_one ((valuation_algebra_map_lt_one (uniform_frame_bounds_of_polynomial_identity b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((coordinate_eq_zero_iff_valuation_lt_one ν c (derivative_coeff_coeff_mem_subring c.eqn.mem)).1 frame_residual))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.valuation_z_lt_one, mul_one, mul_one]

theorem prime_ideal_extension_step (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (fde_100 G)) = 1 ∧ ∀ b' : PolynomialIdentityWitness L W,
    b'.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f → b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := finsum_over_fiber_eq_base_add_ite ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := finsum_over_fiber_eq_base_add_ite ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((uniformizer_properties (t0.2 i)).2.1.trans (uniformizer_properties o₂).2.1.symm)
  have frame_residual : complex_coordinate_components f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, mul_vec_eq_zero_of_det_ne_zero⟩ := s2 frame_residual
  obtain ⟨t2, matrix_submodule_bound_combined⟩ := t2 frame_residual
  have analytic_jet_coordinates := second_derivative_component_ne_zero ν c o frame_residual
  have indexed_univariate_polynomial : complex_coordinate_components f z b (deriv_coordinate_ratio (deriv_coordinate_ratio G)) = 0 := by simpa using t2
  have k : complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) + complex_coordinate_components f z b (derivative (derivative G)) * σ = -complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - indexed_univariate_polynomial)
  have binary_component : complex_coordinate_components f z b (deriv_coordinate_ratio (derivative G)) ≠ 0 := fun i => mul_ne_zero analytic_jet_coordinates s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (coordinate_ne_zero_iff_valuation_one ν c (derivative_ratio_coeff_mem (derivative_coeff_coeff_mem_subring c.eqn.mem))).1 binary_component
    have := small _ (valuation_le_one_of_mem_gen ν c) ((coordinate_eq_zero_iff_valuation_lt_one ν c (derivative_ratio_coeff_mem (derivative_ratio_coeff_mem c.eqn.mem))).1 indexed_univariate_polynomial) (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring c.eqn.mem))
    rw [fde_100, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (fiber_has_at_most_two_points ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨mul_vec_eq_zero_of_det_ne_zero (k ▸ neg_ne_zero.2 binary_component), o, n⟩
    · exact ⟨matrix_submodule_bound_combined (by simpa using binary_component), o₂, n₂⟩

end w_arith.UniformTestBounds.ValuationExtensions
