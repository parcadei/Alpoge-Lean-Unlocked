import P.ExistsColumnChoiceForDetProduct_M81000
import P.ExistsRingMapsWithNilpotentImages_M22643
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPowerSeries
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : WeightedLieBasis n l} {μ ν : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {g u x : transform_compatible n A}
theorem mul_right_cancel_of_regular (r : IsRegular (p : A)) (h : bounded_lattice_pairs_of_mem p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  smul_cancel_of_regular (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem exists_scaled_left_inverse (r : IsRegular (p : A)) (h : bounded_lattice_pairs_of_mem p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  smul_cancel_of_regular (is_regular_det_of_prime_regular r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem parabolic_of_padic_product (r : IsRegular (p : A)) (h : bounded_lattice_pairs_of_mem p H Λ N x) (k : bounded_lattice_pairs_of_mem p H Λ N (g * x)) : L.SurjectiveParabolicLieEndomorphism H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine smul_cancel_of_regular (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc] using mul_right_cancel_of_regular r h this
theorem conj (P : comm_ring_condition p A) (h : bounded_lattice_pairs_of_mem p H ⊤ (2 * N) x) (a : ProductFieldAutomorphism H.L u) (c : val_166 p (4 * N + 1) u 1) : ∃ g, ProductFieldAutomorphism H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := exists_scaled_left_inverse P.1 h
  choose v wed_100 using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext wed_100)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (is_unit_of_congruent P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), parabolic_of_padic_product P.1 h (k ▸ valuation_eq_one_of_mul_eq_one h (padic_subfield_at_zero (exists_bounded_projective_scaling a)))⟩, k⟩
theorem differentiable_update (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : bounded_lattice_pairs_of_mem p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine parabolic_conjugation_integrality (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem integral_exponent_matrix_bound (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : bounded_lattice_pairs_of_mem p H ⊤ (2 * N) (integral_exponent_matrix p H μ N ν A) :=
  differentiable_update (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem bifiltration_of_mem_group (h : g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ⊤) : RingBifiltration H μ g :=
  (sup_le (c := (⟨⟨{g | RingBifiltration H μ g}, exists_leibniz_correction⟩, MonotoneOrbitBounds.ring_bifiltration_one⟩ : Submonoid (transform_compatible n A))) (fun _ t => (exists_diagonal_with_prescribed_norms t).elim fun d e => e ▸ ring_bifiltration_diagonal_1 d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : RingBifiltration H μ (ad H.L A (Pi.single i 1)) := complex_eigenspace_factorization.2 (valuation_tuple_equivalent.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [growth_subalgebra.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, exists_leibniz_correction f f j k q, MonotoneOrbitBounds.ring_bifiltration_one j k q, smul_zero, add_zero]))) h
end
def embedding_period_pair_and_inverse_conditions : Prop := embedding_family_condition fun {p} e _ => (∀ g ∈ growth_subalgebra.G e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) (⊤ : Subring e.W), ProductFieldAutomorphism e.H.L g) ∧
  (∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, ∃ g' ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, bounded_lattice_pairs_of_mem p e.H ⊤ (2 * N) x ∧ RingBifiltration e.H e.μ x
theorem ideal_prime_condition_of_valuation (w : automorphic_norm_condition_1) (rel : growth_subalgebra.siegel_family_number_field_valuation_condition) : embedding_period_pair_and_inverse_conditions := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (is_unit_of_congruent (exists_nonarchimedean_approximation w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨valuation_eq_one_of_mul_eq_one (integral_exponent_matrix_bound (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) q) (padic_subfield_at_zero (exists_bounded_projective_scaling (r g m.1).1)), exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (bifiltration_of_mem_group m.1)⟩⟩

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {d k M N : ℕ}
theorem denominator_eq_one_of_valuation {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : prime_matrix_type p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, exists_monic_division_degree_bound⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine not_dvd_den_of_padic_norm_le_one (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ exists_monic_division_degree_bound
  · exact exists_monic_division_degree_bound.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (padic_inv_norm_le_of_dvd _ _) (norm_nonneg _) (u _)
theorem exists_matrix_prime_smul (c : d.Coprime p) (h : WeightedPullbackData D D (d * k) α) (u : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p M) : WeightedPullbackData D D k α := by
  have v := unit_condition_iff_cartier.1 u.2.2
  rw [inv_skew_adjoint_eq h] at v
  obtain ⟨a, b, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := weighted_pullback_self_iff.1 h
  exact weighted_pullback_self_iff.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => denominator_eq_one_of_valuation c (is_integral_adjoin_iff_monic_eval_eq_zero.2 curve_point_vanishing_of_fiber_hypotheses i j) fun q => cartier_operator_and_inv u i j,
    is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => denominator_eq_one_of_valuation c (is_integral_adjoin_iff_monic_eval_eq_zero.2 integer_ring_criterion_of_saturation i j) fun q => v q i j⟩
theorem exists_multiple_of_eigenvalue_mem (D : IsHypersurfacePresentation) (L j : ℕ) : ∃ κ : transform_compatible D.n (ZMod L) → transform_compatible D.n (EventuallyRingHom p), (∀ i, κ i ∈ exists_subgroup_matrix_decomposition D p 3) ∧
    ∀ α, WeightedPullbackData D D (p ^ j) α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → ∃ i, matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) (κ i) := by
  have : ∀ i : transform_compatible D.n (ZMod L), ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ α B, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = ((p ^ j : ℕ) : ℚ) • α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → B.map Int.cast = i →
      matrix_congruent_at_level L (skew_adjoint_of_hermitian_contraction p α) κ := fun i => by
    by_cases h : ∃ α B, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B = ((p ^ j : ℕ) : ℚ) • α ∧ skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', evr_100, blm_100, def_100⟩ := h
      refine ⟨_, blm_100, fun α B a1 _ a3 => matrix_congruent_of_equiv prod_vars_is_homogeneous ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (def_100.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← evr_100]
      exact Matrix.ext fun r s => by simpa [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, one_mem_matrix_set, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (weighted_pullback_self_iff.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def parity_transform {L : ℕ} {a : OrthogonalParitySystem e L} (N : ℕ) (a' : OrthogonalParitySystem e L) (κ : transform_compatible D.n (EventuallyRingHom p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : valuation_polynomial_data_1 e) : Prop :=
  ∃ α y, WeightReflectionOrbit e N α y ∧ IndicatorDecomposition e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def extend_with_witnesses : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {L _ U _} I => U.auxiliary_matrix_minor → ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, U.polynomial_ideal_point_set_condition {z | ∃ x' g, ProductFieldAutomorphism e.H.L g ∧ parity_transform N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem pow_ratio_bounds_of_mul_eq (w : automorphic_norm_condition_1) (prime_ideal_matrix_lift : embedding_period_pair_and_inverse_conditions) (definable_coordinate_bounds : finite_family_index_3) (compatible_lift_of_unit_eval : valuation_polynomial_compatibility_1) (transfer_invariant_valuation_predicate : even_theta_relations_condition_5) : extend_with_witnesses := predicate_modus_ponens (toE prime_ideal_matrix_lift) <| predicate_modus_ponens definable_coordinate_bounds <| predicate_modus_ponens compatible_lift_of_unit_eval <| predicate_modus_ponens transfer_invariant_valuation_predicate <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ transfer_invariant_valuation_predicate _ compatible_lift_of_unit_eval _ ⟨E₀, definable_coordinate_bounds⟩ _ prime_ideal_matrix_lift N M c a m U φ I l nb mollify_support_and_fderiv _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := prime_ideal_matrix_lift.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := e.integral_matrix_bound_data.fin M c
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_multiple_of_eigenvalue_mem (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (exists_fiber_sum_ge_div mollify_support_and_fderiv (compatible_lift_of_unit_eval _ E₀ definable_coordinate_bounds M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × transform_compatible D.n (ZMod (3 * M)) => {z | ∃ x' g, ProductFieldAutomorphism e.H.L g ∧
    parity_transform N i.1.1 (κ i.2) (z.comp I.x) x' (g * (integral_exponent_matrix p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, shifted_commutator_sandwich_eq_zero i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, finite_prime_condition_of_max_valuation_diff, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := definable_coordinate_bounds
  obtain ⟨τ, s, hs, ⟨h, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩, v⟩ := f.ty2 N ν hν
  have k := weighted_pullback_comp (weighted_pullback_comp ist_100 (exists_weighted_pullback_of_prime_power f.del.1 f.del.2 N).1) (exists_left_inverse_pullback hb)
  obtain ⟨d', β', h_loc_14641, hb', mem_level_three_of_related⟩ := (transfer_invariant_valuation_predicate.2.2.1 _ (skew_adjoint_mem_fiber k)).2
  rw [inv_skew_adjoint_eq hb', ← local_matrix_map_mul] at mem_level_three_of_related
  replace hb' := exists_left_inverse_pullback hb'
  generalize β'⁻¹ = β' at hb' mem_level_three_of_related
  have cubic_threshold_le : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, inv_mul_of_weighted_pullback hb, mul_one]
  have ha : WeightedPullbackData D D (p ^ (2 * N)) _ := exists_matrix_prime_smul (h_loc_14641.mul_left cd) (by convert weighted_pullback_comp hb' k using 1; ring) mem_level_three_of_related
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at cubic_threshold_le ha mem_level_three_of_related
  obtain ⟨a', m', coordinate_values, E', u'⟩ := map_ring_bifiltration_exp_mul_exp _ (e.norm_sq_mul_pow_le_sum_of_squares _ _ _ ha (integral_condition_of_series_eval u))
  obtain ⟨i, hi⟩ := mul_106 α ha mem_level_three_of_related
  obtain ⟨x, ε₀, -, e2, -, spe_100, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (loc_embedding_injective e.toLoc)) (mul_right_cancel_of_evaluation u (show bounded_weighted_family_estimate e ε₀ * E = bounded_weighted_family_estimate e ε * E by
    simpa only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one] using congrArg (fun x : OrthogonalTripotentDecomposition e => x * intermediate_field_of_polynomial_hypotheses β⁻¹) (spe_100.trans finite_prime_condition_of_max_valuation_diff.symm)))
  obtain ⟨x', ε', rfl, f2, -, lie_bracket_matrix_intertwine, -⟩ := r M c a' (f1 m') β' coordinate_values E' ⟨d', h_loc_14641, hb'⟩ (height_action_comp def_101 cubic_threshold_le ▸ u')
  have b := siegel_arithmetic_action_mul (exists_bounded_projective_scaling (prime_ideal_matrix_lift.1 _ m₀.1)) (map_aeval_matrix (exists_bounded_projective_scaling I.fr.1.1) z)
  obtain ⟨g, g2, lift_compatibility_of_intertwining⟩ := conj (exists_nonarchimedean_approximation w _).2.1 (integral_exponent_matrix_bound (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) hν) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling e2) (eval_fixed_of_mem b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (analytic_at_det_of_entries b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact analytic_slice_decomposition.matrix_mul_entry_mem (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (siegel_arithmetic_action_mul (eval_fixed_of_mem (exists_bounded_projective_scaling f2)) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling (prime_ideal_matrix_lift.1 s (Submonoid.mem_sup_left hs.1))) (exists_bounded_projective_scaling g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_loc_14641, mul_one β ▸ weighted_pullback_comp hb (weighted_pullback_self hb'.1), one_mul β' ▸ weighted_pullback_comp (weighted_pullback_self hb.1) hb', rfl, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (integral_exponent_matrix p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * integral_exponent_matrix p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (analytic_at_det_of_entries b), mul_assoc s, ← mul_assoc (integral_exponent_matrix _ _ _ _ _ _), ← lift_compatibility_of_intertwining]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := exists_diagonal_with_prescribed_norms ht
  obtain ⟨s, rfl⟩ := exists_diagonal_with_prescribed_norms hs.1
  have cm : diagonal t * bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) = bounded_weighted_family_estimate e (diagonal s * integral_exponent_matrix p e.H e.μ N ν e.W) * diagonal t := by
    rw [integral_exponent_matrix, diagonal_mul_diagonal, show bounded_weighted_family_estimate e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : bounded_weighted_family_estimate e ε'⁻¹ * bounded_weighted_family_estimate e ε' = 1 := by
    rw [← action_mul_apply, nonsing_inv_mul _ (dyadic_weighted_fiber_estimate f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = bounded_weighted_family_estimate e _ * E
  rw [← mul_one α, ← mul_inv_eq_one_of_weighted_pullback hb, ← mul_assoc, cubic_threshold_le, ← Matrix.one_mul E', ← i, matrix_lift_mul_2, matrix_lift_mul_2, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), lie_bracket_matrix_intertwine, Matrix.mul_assoc _ (bounded_weighted_family_estimate e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, action_mul_apply _ F, ← Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), cm, Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), ← finite_prime_condition_of_max_valuation_diff, action_mul_apply ε'⁻¹, action_mul_apply _ ε₀]
  simp only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one]

end finite_scale_index.period_coordinate_list.polynomial_base
