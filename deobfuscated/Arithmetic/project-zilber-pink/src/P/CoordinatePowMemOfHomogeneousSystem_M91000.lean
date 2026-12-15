import P.DistLeOfRareResidueError_M86397
import P.BlockMemLieAlgebraIff_M85169

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix BoundedLieFiltration MvPowerSeries

theorem weight_add_degree_le (s : HomogeneousMonomialCircuit) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem coordinate_bounds_map {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : transform_compatible n A) (N : ℕ) : coordinate_bounds_double_dim ψ (G.map τ) (Γ.map τ) N = (coordinate_bounds_double_dim φ G Γ N).map τ := by
  have : twisted_matrix_product ψ (G.map τ) N = (twisted_matrix_product φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [twisted_matrix_product, twisted_matrix_product, ih, Matrix.map_mul, local_number_field_estimate e]
  rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, this, Matrix.map_mul, local_number_field_estimate (pow_comp_of_intertwining e N)]
theorem map_lie_coordinate_transform {n l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (lie_coordinate_transform H μ A).map τ = lie_coordinate_transform H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [lie_coordinate_transform, apply_ite τ])
theorem coordinate_pow_mem_of_homogeneous_system {n l p N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : PairedRepresentationBounds H μ S) (r : IsRegular (p : O))
    {M : transform_compatible n S} {Z : complex_coordinate_condition n O} (z : wit_100 H μ Λ Z) (F : RingBifiltration H μ (ex H Z * M.map ι)) (u : bounded_lattice_pairs_of_mem p H Λ N (M.map ι)) :
    (∃ k, ι (exists_computable_bound H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (exists_computable_bound H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : wit_100 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.ex_mul_ex_eq_one_of_add_eq_zero z, one_mul, ← Matrix.map_mul, adjugate_mul, map_sum_smul_matrix, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : RingBifiltration H μ (M.adjugate.map ι * ex H (-Z)) := ring_bifiltration_of_mul_right F (by rw [det_mul]; exact (analytic_at_det_of_entries (E'.extension_condition_of_polynomial_subspace z)).isRegular.mul (is_regular_det_of_prime_regular r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := idempotent_lift_bound ι (h := E.h) (map_lie_coordinate_transform H μ ι) int_102 (E'.exists_rational_representation_matrix z') (by rw [E.map_paired_representation ι E']; exact E'.exp_mul_vec_eq_add z') (lie_transform_fixes z)
    (by rw [E.map_paired_representation ι E']; exact E'.lie_transform_mul_vec_eq_zero) (E'.lie_transform_mul_absorb.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (det_dvd_delta e)⟩, b⟩

theorem prime_ideal_of_ring_and_support (hP : pair_lift_with_constant_coefficients) (hO : ring_bifiltration_of_corrected_pair) (hH : prime_ideal_lift_condition) : prime_ideal_congruence_condition := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := hH s
  obtain ⟨integer_ring_criterion_of_saturation, c0, h4⟩ := lie_word_functional_of_index_bounds s.hH.1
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
