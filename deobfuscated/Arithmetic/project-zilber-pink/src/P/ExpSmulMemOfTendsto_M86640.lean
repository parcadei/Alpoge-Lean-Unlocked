import P.BifiltrationAndDerivCompatibilityOfOve_M13008
import P.IntegralDifferentialHypothesis_M26789
import P.ValueDirectSumGeLogCard_M72776

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}
open MvPowerSeries

variable (p m A) in
abbrev base_point_ideal : Ideal (BasePointFreeForms m A) := span (insert (p : BasePointFreeForms m A) (Set.range X))
theorem prime_mem_base_point_ideal : (p : BasePointFreeForms m A) ∈ base_point_ideal m p A := Ideal.subset_span (.inl rfl)
theorem variable_mem_base_point_ideal (i) : X i ∈ base_point_ideal m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem map_base_point_ideal_mem (f : BasePointFreeForms m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ base_point_ideal m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem exists_dual_tangent_expansion (ok : a.AffineRelationSystem p H μ Λ) (P : comm_ring_condition p A) (c : IsAdicComplete (base_point_ideal m p A) (BasePointFreeForms m A)) (x : R →+* A) : ∃ θ : R →+* BasePointFreeForms m A,
    dist_le_of_observable_family_close (base_point_ideal m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.exists_unique_adic_variable_lift _ _ c prime_mem_base_point_ideal (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using variable_mem_base_point_ideal i
  exact ⟨θ, h, SplitInvariantFrame.ext ok.exists_unique_adic_variable_lift (mem_span_singleton_self (p : A)) (fun f => by
    simpa using map_base_point_ideal_mem constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem exp_smul_mem_of_tendsto (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (abs_sum_le_of_forall_le : matrix_ideal_hypothesis) (intermediate_field_ideal_bound : prime_ideal_extension_condition) : integral_differential_hypothesis_1 := fun s => by
  obtain ⟨c1, c0, K⟩ := exists_adic_lifting_threshold s.hH.1
  obtain ⟨c2, -, abs_sum_le_of_forall_le⟩ := abs_sum_le_of_forall_le _ _ s.H s.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, intermediate_field_ideal_bound⟩ := intermediate_field_ideal_bound s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok cont_diff_at_smul_fderiv_apply ⟨hm, -, -, p1, p2, projection_eq_of_bracket_eq_zero⟩ g1 g2 fl fb adjoint_commutator_estimate fj h_loc_24768 reduction_lifts_iff_dvd_sub graded_fraction_index_bound h_arg_13944
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have abs_sum_le_of_forall_le := abs_sum_le_of_forall_le ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, auxiliary_coefficient_polynomial, -, h_le_7245, ⟨-, sσ⟩, -⟩ := exists_bounded_degree_coefficients.2 p e
  obtain ⟨h_ne_99, h_arg_2114, homogeneous_relation_matrix, sat⟩ := r.matrix_bound_of_embedding_weights
  obtain ⟨-, l1, ClosedProjectiveEmbedding, -⟩ := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ hp auxiliary_coefficient_polynomial h_le_7245
  obtain ⟨⟨Φ, h_le_3792, -⟩, h_arg_737, PB, -, un, -, coordinate_transform, -⟩ := zero_free_polydisc_iff_ring_bifiltration p m _ _ hp ClosedProjectiveEmbedding (l1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1)
  obtain ⟨⟨Ψ, h_arg_4966, -⟩, h_arg_5541, PQ, -, -, -, differential_coefficient_eval, -⟩ := zero_free_polydisc_iff_ring_bifiltration p m _ _ hp h_ne_99 h_arg_2114
  obtain ⟨θ, h_le_4518, h_loc_18791, h_loc_8123⟩ := exists_dual_tangent_expansion I.ok.1 ClosedProjectiveEmbedding coordinate_transform f
  obtain ⟨F', constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1⟩ := exists_dual_tangent_expansion I'.ok.1 h_ne_99 differential_coefficient_eval F
  obtain ⟨β, hβ⟩ : ∃ β : BasePointFreeForms m _ →+* BasePointFreeForms m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ differential_coefficient_eval (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (variable_mem_base_point_ideal i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, h_arg_4966.2.2.2], fun i => by simp [hβ, h_arg_4966.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, h_le_3792.2.2.2, r.exists_uniform_valuation_bound_of_is_algebraic.2.1], fun i => by simp [hβ, h_le_3792.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : transform_compatible e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have matrix_lattice_of_coprime_level : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.matrix_lattice_of_coprime_level i).2, (I'.matrix_lattice_of_coprime_level i).2, hm.2]
  have h_loc_24768 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun h_loc_24768
  have h_loc_1502 : F'.comp π = β.comp θ := SplitInvariantFrame.ext I.ok.1.exists_unique_adic_variable_lift prime_mem_base_point_ideal (fun u => by
    simpa [hβ, h_loc_24768] using sub_mem (constraint_indicator_product (π u)) (map_base_point_ideal_mem β prime_mem_base_point_ideal (fun i => by simpa [hβ] using variable_mem_base_point_ideal i) (h_le_4518 u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_loc_8123, matrix_lattice_of_coprime_level, binary_cubic_value_1, ← matrix_lattice_of_coprime_level, h_loc_24768, hβ, map_add, map_C, map_X]
  have h_loc_15916 : θ.comp U.j = C.comp C := (eq_of_adic_matrix_bounds prime_mem_base_point_ideal (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (h_le_7245 b))
    (x := (C.comp f).comp U.j) fun c => h_le_4518 _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, pair_eq_code_of_equality, -⟩ := K.exists_unique_controlled_fiber_map I.ok.1 PB (h_arg_737 _ h_le_3792) θ
  obtain ⟨up, T, t1, t2⟩ := K.adic_lift_of_frobenius_compatibility I.ok.1 PB I.ok.2.2 pair_eq_code_of_equality (Nat.lt_succ_self _) auxiliary_coefficient_polynomial (j := θ.comp U.j) (by
    rw [h_loc_15916]; exact RingHom.ext fun c => (h_le_3792.2.2.2 _).trans (congrArg C (r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.exists_unique_controlled_fiber_map I'.ok.1 PQ (h_arg_5541 _ h_arg_4966) F'
  obtain ⟨G₂, f2, -⟩ := K.exists_unique_controlled_fiber_map ok PQ (h_arg_5541 _ h_arg_4966) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [com_120] using K.controlled_fiber_map_comparison_1 I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [differential_transform_compatible, one_map_dual_derivation, zero_add, one_mul, mul_one]; simp only [matrix_lattice_of_coprime_level, projection_eq_of_bracket_eq_zero]; rfl) (K.controlled_fiber_map_of_commutes I.ok.1 V.pad p1) (by simp [com_120, p2]) f1
      (h_loc_1502 ▸ controlled_fiber_map_comp pair_eq_code_of_equality β eβ)
  have curve_point_vanishing_of_fiber_hypotheses : com_120 Ψ (T.map β) G₂ (g.map F') := by
    have c := K.controlled_fiber_map_comparison_1 I'.ok.1 PQ ok (fun i => fl _) fb adjoint_commutator_estimate f1 f2
    obtain ⟨_, q⟩ := (padic_subfield_map up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun h_loc_1502 _, com_120, Matrix.map_mul, mul_assoc, ← show _ = _ from map_of_intertwining t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact mul_right_cancel_of_regular (PQ.1.pow _) q c
  subst joint_observable_filtration
  have pol_113 := map_aeval_matrix (exists_bounded_projective_scaling g1) F'
  obtain ⟨f', k, ⟨shifted_commutator_sandwich_eq_zero, -, G₃, map_ring_bifiltration_exp_mul_exp, curve_point_bound_of_auxiliary_bounds⟩, t⟩ := intermediate_field_ideal_bound p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok cont_diff_at_smul_fderiv_apply reduction_lifts_iff_dvd_sub graded_fraction_index_bound h_arg_13944
    (map_aeval_matrix pol_113 constantCoeff).1 (eventually_comap_eq t1 _) (controlled_fiber_map_comp f2 _ (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp h_arg_4966).symm) (mm T ▸ map_of_intertwining curve_point_vanishing_of_fiber_hypotheses _ (constant_coeff_comp_frobenius zero_free_polydisc_iff_ring_bifiltration hp h_arg_4966).symm)
  obtain ⟨⟨z, κ⟩, ⟨evr_100, blm_100, ⟨h_arg_13656, lie_bracket_matrix_intertwine, valuation_extension_of_approximation⟩, Y, t', split_variable_equiv⟩, -⟩ := abs_sum_le_of_forall_le _ m _ Φ f' G₃ T k h_le_3792 ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (homogeneous_relation_matrix.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ witt_lift_of_coordinate_congruence r.ι h))))) map_ring_bifiltration_exp_mul_exp t1 shifted_commutator_sandwich_eq_zero curve_point_bound_of_auxiliary_bounds
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (abs_sum_le_of_forall_le _ m _ Ψ _ _ _ _ h_arg_4966 inferInstance (controlled_fiber_map_comp map_ring_bifiltration_exp_mul_exp r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1) (eventually_comap_eq t1 β)
    (map_aeval_matrix shifted_commutator_sandwich_eq_zero r.ι) ((mm T).symm ▸ map_of_intertwining curve_point_bound_of_auxiliary_bounds r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1)).unique ⟨eval_fixed_of_mem pol_113, exists_nonzero_product_inv_mem (induced_homology_map g2 _) (analytic_at_det_of_entries pol_113), ⟨_, f2, continuous_at_period_matrix curve_point_vanishing_of_fiber_hypotheses (analytic_at_det_of_entries pol_113)⟩, _, t, by
      rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries pol_113)]; exact nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix pol_113 _))⟩ ⟨map_aeval_matrix evr_100 β, induced_homology_map blm_100 β,
      ⟨_, controlled_fiber_map_comp lie_bracket_matrix_intertwine β eβ, map_of_intertwining valuation_extension_of_approximation β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ self_adjoint_lie_projection_map_1 r.ι (witt_lift_of_coordinate_congruence _) t', by rw [mm, ← Matrix.map_mul, split_variable_equiv]⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, h_loc_15916]; exact RingHom.ext fun c => by simp,
    h_loc_18791 ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.matrix_lattice_of_coprime_level i).2, RingHom.comp_apply, h_loc_8123, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, h_loc_1502, ?_⟩
  · rw [← map_natCast C p, analytic_slice_decomposition.constant_dvd_iff_dvd_coeff_1] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun bracket_quadratic_form_le u).symm⟩
  · exact ⟨_, congrFun (congrFun ((map_weighted_eval_sum_iff (analytic_at_det_of_entries evr_100) β).trans ((congrArg _ definable_formula_exists_arrays.symm).trans (nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries pol_113)))) i) j⟩

end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
