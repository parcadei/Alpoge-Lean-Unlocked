import P.CoordinatePowMemOfHomogeneousSystem_M91000
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
import P.IrreducibilityBoundsOfStandardGrowth_M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix BoundedLieFiltration MvPowerSeries
theorem matrix_ideal_of_finite_support (hP : matrix_ideal_stability) (hO : matrix_ideal_lifting) (hH : filtered_membership_of_coefficient_not_dvd) : ideal_membership_condition := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := hH s
  obtain ⟨integer_ring_criterion_of_saturation, c0, h4⟩ := irreducibility_bounds_of_standard_growth s.hH.1
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := weight_add_degree_le e.toHomogeneousMonomialCircuit
  have W := r.exists_uniform_valuation_bound_of_is_algebraic.1.1
  obtain ⟨O, affine_lie_morphism_of_torsion_fixed, homogeneous_relation_matrix, sat⟩ := r.matrix_bound_of_embedding_weights
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.exists_uniform_valuation_bound_of_is_algebraic.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨eventually_comap_eq a.wn.1 _, eventually_comap_eq a.wn.2 _⟩, padic_subfield_map a.up _, map_of_intertwining a.adjoint_commutator_estimate _ r.exists_uniform_valuation_bound_of_is_algebraic.2.1⟩
  have un : ∀ G : transform_compatible _ (BasePointFreeForms 1 e.W), ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ (G.map r.ι)) := fun G u =>
    is_unit_of_not_mem_maximal homogeneous_relation_matrix ((Ideal.span_singleton_le_iff_mem _).2 (exists_section_derivative_matrix O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O affine_lie_morphism_of_torsion_fixed
    (fun a h => Ideal.mem_span_singleton.1 (homogeneous_relation_matrix.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [coordinate_bounds_map r.exists_uniform_valuation_bound_of_is_algebraic.2.1] at F up
  obtain ⟨⟨k, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩ := coordinate_pow_mem_of_homogeneous_system r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, spe_100⟩ := val r.ι sat O.1 (fun t => homogeneous_relation_matrix.ne_top (Ideal.span_singleton_eq_top.2 t)) bracket_quadratic_form_le
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (constant_dvd_iff_dvd_coeff.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (spe_100 _ (definable_formula_exists_arrays i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := ideal_tuple_det_bound (lie_coordinate_transform e.H e.μ e.W) (map_lie_coordinate_transform e.H e.μ (C : e.W →+* BasePointFreeForms 1 e.W)) (ideal_tuple_adjugate (power_series_evaluation_compatibility (section_factor_comp_translation r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.2) hp.two_le (twisted_matrix_product r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => projective_degree_iff_ratios_mem.2 (d1 i j)) (fun i j => projective_degree_iff_ratios_mem.2 (d2 i j)) N))
  refine (index_le_of_coeff_not_dvd W.1 (Eq.mp (congrArg (ideal_tuple_condition _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
