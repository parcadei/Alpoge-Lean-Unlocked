import P.OrderedFamilyIsoMap_M11982
import P.WeightedIrreducibilityBounds_M56581
import P.ExistsAffineRelationSystem_M03887
import P.ExistsBoundedCounterexampleCondition_M42346

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.valuation_matrix_subring AckermannBounds_1 IsLocalRing
open period_coordinate_list.MatrixModules (local_bounds_iff_integral_multiple kernel_bracket_entry)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {R b : ℕ}

theorem exists_finite_form_family {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {l} {H : WeightedLieBasis s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : ContainsSpecialLinear_1 R)
    (sz : Sc R H.L) (e : TupleClosureAxioms R 6 ≤ b) : ∃ 𝒬, C.BoundedHomogeneousMonomialCircuit b s H μ 𝒬 := by
  have σ := d.2.1
  have h := lower_bound_of_contains_special_linear hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := exists_bounded_polynomial_family H σ hR sz
  obtain ⟨c', c2, norm_kronecker_eq_mul⟩ := exists_uniform_affine_relation_system H σ hR sz
  obtain ⟨c'', curve_point_vanishing_of_fiber_hypotheses, -, eta_100⟩ := height_pair_log_bound _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := exists_finite_rational_representatives σ sz h
  have tendsto_inv_pow_at_top_zero : R ≤ b := (le_iterate_bounded_step 6 R).trans e
  have add_le_mul_add_div : TupleClosureAxioms R 3 ≤ b := (iterate_le_iterate_of_le (by omega) R).trans e
  have z : ∀ {x : ℤ}, SeparatingRingProjections R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans tendsto_inv_pow_at_top_zero)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (affine_relation_system_mono (le_max_left _ _) ok) g, fun μ =>
    ⟨mem_group_and_weight_eq ⊤ g, fun h => norm_kronecker_eq_mul k (affine_relation_system_mono (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      nilpotent_adjoint_analytic_criterion number_field_valuation_condition_holds_1 zilber_pink_height_bound_holds_2 integral_form_exists binary_lie_comparison_property.valuative_polynomial_hypothesis_holds finite_scale_index.RankedValueSpace.MatrixPolynomial_1.valuation_matrix_field_condition H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans tendsto_inv_pow_at_top_zero, fun i j k => z (sz.c i j k)⟩,
    ((index_le_size σ).trans sz.1).trans tendsto_inv_pow_at_top_zero, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans add_le_mul_add_div, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 add_le_mul_add_div)⟩⟩, ⟨S, fun δ u i j => is_dependent_over_set_mono_1 (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [SeparatingRingProjections, pow_one]; omega
  have un : ∀ c ≤ CompatibleLevelOperators R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (bound_of_large_radius h)).trans ((iterate_le_iterate_of_le (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (term_le_fibre_bound h))).ne_zero
  have w : ∀ u : transform_compatible s.N k, Commute u (parabolic_conjugation_integrality s k) ↔ is_admissible_transform H μ u := fun u => (commute_iff_equal_weights_of_ne_zero h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (un c c1))
  obtain ⟨g', g1, g2⟩ := binary_lie_comparison_property.exists_right_inverse_mem (separated_weights_of_factorial_unit_1 σ sz h le_rfl k (un _ (norm_word_sum_le h (by omega)))).1.toPairedRepresentationBounds
    (norm_kronecker_eq_mul k (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (un c' (c2.trans (norm_word_sum_le h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := eta_100 (homogeneous_pullback_vanishing ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (un c'' (curve_point_vanishing_of_fiber_hypotheses.trans (norm_word_sum_le h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨triple_sub_one_mul_eq_zero, u4⟩ := mem_group_and_weight_eq ⊤ u u1
  rw [mul_one, one_mul] at mem_subfield_of_algebraic_sequence
  exact ⟨u, ((sep u).1 triple_sub_one_mul_eq_zero).1, (w u).2 u4, ((sep u).1 triple_sub_one_mul_eq_zero).2, (congrArg (· * g) mem_subfield_of_algebraic_sequence.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem exists_bounded_circuit_and_coordinate_model (o : coefficient_data_finite_prime_condition) (D : IsHypersurfacePresentation) (hR : ContainsSpecialLinear_1 R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : integral_matrix_polynomial_bound.ValuativeRankOneBounds) (l : ℕ) (H : WeightedLieBasis s.N l), ∃ ν 𝒬 E₀, C.BoundedHomogeneousMonomialCircuit b s H ν 𝒬 ∧ ProductCoordinateModel D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, evr_100, ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩, blm_100⟩ := o D
  have h := lower_bound_of_contains_special_linear hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := differential_span_of_derivation_stability σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (binary_lie_comparison_property.Mat_100.exi_104 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have transfer_invariant_valuation_predicate : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.transfer_invariant_valuation_predicate _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := exists_finite_form_family (s := ⟨s.N, H'.L, s.w, transfer_invariant_valuation_predicate, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (term_le_fibre_bound h)) sz (((transform_le_transform_iff.iterate 6 (bound_of_large_radius h)).trans ((iterate_tuple_closure 6 2).le.trans (special_linear_small_rank hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, transfer_invariant_valuation_predicate, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, evr_100, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, local_bounds_iff_integral_multiple.1 (((local_bounds_iff_integral_multiple.2 hm).exi_104 i).mul (local_bounds_iff_integral_multiple.2 (d1 ▸ f2))),
    fun x => by rw [← map_ring_bifiltration_exp_mul_exp, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', lie_bracket_matrix_intertwine], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.exi_101 D.y₀) 0 fun j r => (bracket_eq_zero_of_fixed j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (bracket_eq_zero_of_fixed j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.complex_structure_intertwine D.y₀) = parabolic_conjugation_integrality s ℂ * (β' * E)
    rw [Matrix.mul_assoc, blm_100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, parabolic_conjugation_integrality, kernel_bracket_entry.2 fun a j z => by rw [t a j z]]

end PolynomialMethods.growth_subalgebra
