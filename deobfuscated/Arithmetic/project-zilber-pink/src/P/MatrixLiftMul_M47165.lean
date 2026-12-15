import P.PairedRepresentationBounds_M64425
import P.PowerBasisDifferentBound_M68619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Finset IsHypersurfacePresentation finite_scale_index.L Complex Polynomial
open integral_matrix_polynomial_bound (Frame AnalyticLocalSection Over WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open RankedValueSpace (RationalMatrixAlgebraConditions transform_compatible_at OrthogonalTripotentDecomposition)

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {d d' : ℕ} {x : complex_coordinate_condition D.n ℝ} {δ α β : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n}
theorem matrix_lift_mul_2 (α β : transform_compatible D.n ℚ) : intermediate_field_of_polynomial_hypotheses (α * β) = intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem action_iff_mul_action (α β : transform_compatible D.n ℚ) : trdeg_of_independent_coordinate_polynomials (D' := D) (α * β) x = trdeg_of_independent_coordinate_polynomials (D' := D) α (trdeg_of_independent_coordinate_polynomials (D' := D) β x) :=
  (congrArg (· *ᵥ x) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec x _ _).symm
theorem matrix_action_eq_arithmetic_action : trdeg_of_independent_coordinate_polynomials (D' := D) (inv_height_bound_iff_mul_mem γ) x = arithmeticAction_1 γ x := congrFun (local_approximation_bound.action_matrix_mul_vec γ) x
theorem weighted_pullback_comp (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) : WeightedPullbackData D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨SurjectiveParabolicLieEndomorphism.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (action_iff_mul_action α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : transform_compatible D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem exists_intertwining_congruence_element (lv : F.CanonicalHeights_1) (h : γ ∈ D.norm_kronecker_eq_mul 3) : WeightedPullbackData D D 1 (inv_height_bound_iff_mul_mem γ) :=
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.Hom D (inv_height_bound_iff_mul_mem γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, inv_height_bound_iff_mul_mem γ⁻¹, k _ (inv_mem h), (lift_mul_inv_and_inv_mul γ).2, (lift_mul_inv_and_inv_mul γ).1, fun i j => by simp [inv_height_bound_iff_mul_mem]⟩
theorem tuple_condition_of_unit (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : complex_scalar_tuple_condition e.v (intermediate_field_of_polynomial_hypotheses α) := fun i j => by
  have := Top.AbsoluteValueExtension.integer_specialization_nonvanishing e.v.nonarchimedean_sum_le_one_mul (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.AbsoluteValueExtension.exists_adjoin_coeffs_of_valuation_cover e.v.nonarchimedean_sum_le_one_mul e.v.hp.1 (valuation_aeval_le_height_pow _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem exists_positive_integral_rescaling (A : transform_compatible D.n ℤ) : complex_scalar_tuple_condition e.v (intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le A)) := tuple_condition_of_unit p.coprime_one_left fun i j => by simp
theorem minor_map_aeval {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : transform_compatible N ℂ} (h : Mri_100 w k) (f : ℂ[X]) : Mri_100 w (aeval k f) ∧ eval_sum_elim_eq_algebra_map_mul q (aeval k f) = aeval (eval_sum_elim_eq_algebra_map_mul q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), block_det_one (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, block_diagonal_mul_2 q ih.1 h⟩

variable (H : IrreducibleChartCriterion e) {c : AnalyticLocalSection e.w C e.s 3} (com_124 : c ∈ e.𝒜 3) {E : OrthogonalTripotentDecomposition e}
include H com_124
theorem exists_section_factorization (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (R : EquivariantDomainMap e x δ) {ξ : c.R →+* e.w.V} (o : c.power_series_evaluation_condition ξ x E) :
    ∃ coordinate_values G, e.ι.comp coordinate_values = ξ ∧ transform_compatible_at e c e.valuation_ring_endomorphism coordinate_values G ∧ Mri_100 e.s.w (G.map (complex_of_rooted_direction_system e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, map_tensor_action_1, z, η, η', K, k, s, s', r, r', g, eq⟩ := exists_rescaled_parameter_bounds H com_124 com_124 cd hk o ((congrArg (c.power_series_evaluation_condition ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have transfer_invariant_valuation_predicate := parabolic_conjugation_integrality F (mem_domain_of_series_evaluation o) (e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration)
  have sp := (weighted_projectors_mul_inverse D x (mem_domain_of_series_evaluation o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have pair_eq_code_of_equality : aeval (intermediate_field_of_polynomial_hypotheses δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have bifiltration_and_deriv_compatibility_of_over : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ definable_coordinate_bounds δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, h_arg_2540⟩ : ∃ P : ℂ[X], (∀ b ∈ definable_coordinate_bounds δ, P.eval b = wt b) ∧ P.map (exists_combined_theta_data e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : exists_combined_theta_data e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.AbsoluteValueExtension.abs_sub_lt e.v.nonarchimedean_sum_le_one_mul ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • block_mem_lie_algebra_iff x) = aeval (intermediate_field_of_polynomial_hypotheses δ) P := matrix_eq_of_agree_on_eigenvectors sp.map pair_eq_code_of_equality fun b z h t => by rw [hw z b h, aeval_mul_vec_of_mul_vec_eq_smul_1 h, ev b (bifiltration_and_deriv_compatibility_of_over b t)]
  have hP : transfer_derivation_bounds e.s E x = aeval k P := analytic_growth_of_local_bounds F ((F.2.1 _).symm.trans (a0 ▸ intertwine_aeval_2 eq P))
  have com_109 : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    analytic_growth_of_local_bounds F ((intertwine_aeval_2 eq _).symm.trans (by rw [pair_eq_code_of_equality, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := etale_coordinates_of_unit_jacobian e H.exists_polynomial_split_frame H.exists_bounded_degree_coefficients a z (fun j => η' (c.t j) - η (c.t j)) (is_unit_jacobian_det (z := ξ)
    (B := (eval_sum_elim_eq_algebra_map_mul e.s.low k - 1) * eval_sum_elim_eq_algebra_map_mul e.s.low K) (by
      rw [sub_mul, one_mul, ← block_diagonal_mul_2 _ g.1 r.g_of_lefschetz_and_symmetric_operators.1, transpose_sub, mul_sub, ← r.eval_complexity_bound, ← r'.eval_complexity_bound, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (complex_of_rooted_direction_system e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (det_add_lower_bound fun b y frame_residual h => not_lt.1 fun l => ?_)
        (det_add_lower_bound fun b y frame_residual h => (r.g_of_lefschetz_and_symmetric_operators.isolate_weight_component _ b y frame_residual h).ge)
      replace h : eval_sum_elim_eq_algebra_map_mul e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := bifiltration_and_deriv_compatibility_of_over _ ((smul_eq_zero.1 ((aeval_mul_vec_of_mul_vec_eq_smul_1 h _).symm.trans (by
        rw [← (minor_map_aeval _ g.1 _).2, com_109]; exact zero_mulVec y))).resolve_right frame_residual)
      have u : eval_sum_elim_eq_algebra_map_mul e.s.low (transfer_derivation_bounds e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [transfer_invariant_valuation_predicate.eval_sum_elim_eq_algebra_map_mul]; simp
      have x0 : block_mem_lie_algebra_iff x ≠ 0 := fun t => frame_residual (by
        rw [transfer_derivation_bounds, t, smul_zero, mulVec_zero, ad_zero_2, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have trace_mul_nilpotent_eq_zero : intermediate_field_of_polynomial_hypotheses δ *ᵥ block_mem_lie_algebra_iff x = (1 : ℂ) • block_mem_lie_algebra_iff x := by
        rw [one_smul]; exact (complexify_mul_vec_1 (exists_positive_trace_ratio δ) x).symm.trans (congrArg block_mem_lie_algebra_iff fx)
      rw [hP, (minor_map_aeval _ g.1 _).2, aeval_mul_vec_of_mul_vec_eq_smul_1 h, ev _ m, (hr _ m).2 1 (bifiltration_and_deriv_compatibility_of_over _ ((smul_eq_zero.1 ((aeval_mul_vec_of_mul_vec_eq_smul_1 trace_mul_nilpotent_eq_zero _).symm.trans (by
        rw [pair_eq_code_of_equality, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 trace_mul_nilpotent_eq_zero).symm.trans (by
          rw [ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_self_1, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact frame_residual u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := exists_residue_matrix_witness H map_tensor_action_1 ζ
  obtain ⟨G, u⟩ := exists_residue_matrix_witness H com_124 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.g_of_lefschetz_and_symmetric_operators.exi_104
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, weight_inequality_of_eventual_comparison transfer_invariant_valuation_predicate (h' := (transfer_derivation_bounds e.s E x).map (exists_combined_theta_data e)) (fun i j l => (congrArg (exists_combined_theta_data e) (transfer_invariant_valuation_predicate i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, intertwine_aeval_2 v, ← congrArg (aeval (k.map (exists_combined_theta_data e))) h_arg_2540]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (exists_combined_theta_data e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem exists_filtered_evaluation {ξ : c.R →+* e.W} {G : transform_compatible e.s.N e.W} (o : c.power_series_evaluation_condition (e.ι.comp ξ) x E) (u : transform_compatible_at e c e.valuation_ring_endomorphism ξ G)
    (fl : Mri_100 e.s.w (G.map (complex_of_rooted_direction_system e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ coordinate_values φ E', b.power_series_evaluation_condition (e.ι.comp coordinate_values) x E' ∧ integral_matrix_polynomial_bound.Lift b φ ∧ integral_matrix_polynomial_bound.RingBifiltration (e.Φ b φ) ∧
      e.valuation_ring_endomorphism.comp coordinate_values = RingHom.comp coordinate_values φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, complex_of_rooted_direction_system e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨is_unit_det_of_mem_group, -⟩, -⟩, rfl⟩ := H.wn 3 c com_124 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : Mri_100 e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := is_unit_det_of_mem_group.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have AnalyticPolynomials_1 : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c com_124 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((is_unit_iff_one_le_valuation_1 e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (complex_of_rooted_direction_system e e.ι) p)).trans_lt (valuation_aeval_le_height_pow _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, combine_algebra_blocks, η, k, y, φ', exists_invariant_of_bounded_degree, ⟨E', o'⟩, s, f', h_loc_15118⟩ := e.integral_matrix_bound_data.can 3 c com_124 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((block_diagonal_mul_2 q (fg.exi_104 i) fg).symm.trans ((congrArg (eval_sum_elim_eq_algebra_map_mul q) i).trans (block_det_one q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [AnalyticPolynomials_1, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, RankedValueSpace.bounded_bilinear_relation_complexity, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := auxiliary_quartic_bounds H combine_algebra_blocks com_124 dvd_rfl dvd_rfl p.coprime_one_left (orbit_approximation_even_scale one_pos) exists_invariant_of_bounded_degree o' (by rw [s, trace_one_ne_zero_of_finite_extension]; exact o)
  obtain ⟨ζ, rfl⟩ := etale_coordinates_of_unit_jacobian e H.exists_polynomial_split_frame H.exists_bounded_degree_coefficients b y _ (is_unit_jacobian_det r.eval_complexity_bound (det_add_lower_bound fun b y frame_residual h => (r.g_of_lefschetz_and_symmetric_operators.isolate_weight_component _ b y frame_residual h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b combine_algebra_blocks φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.g_of_lefschetz_and_symmetric_operators.exi_104
  obtain ⟨-, -, h, hΦ⟩ := (e.integral_matrix_bound_data.phi 3 b combine_algebra_blocks).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (complex_of_rooted_direction_system e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (complex_of_rooted_direction_system e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (exists_combined_theta_data e))).mul (fl.mul r.g_of_lefschetz_and_symmetric_operators.1)).mul ((Mri_100.map h_loc_15118 (map_zero _)).exi_104 j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change Mri_100 e.s.w (Y'.map (complex_of_rooted_direction_system e e.ι) * ((e.Φ b φ').map (complex_of_rooted_direction_system e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, combine_algebra_blocks, ζ, φ', E', o', f', h_loc_15118, (H.ty 3 b combine_algebra_blocks φ' f' _ _ Y' t').2 ((dual_filtration_iff e).2 fun i k l => inj _ (this i k l))⟩

omit H com_124
theorem ranked_height_criterion (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (lv : F.CanonicalHeights_1) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : fib_100.integer_exponent_data) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (ok : RankedValueSpace.prime_integrality_condition_1) (ty : RankedValueSpace.ranked_value_intermediate_field_condition)
    (nat : RankedValueSpace.padic_intertwiner_criterion) (fb : RankedValueSpace.ComplexMatrixHypotheses) (exists_congruent_lift_of_small_coordinates : RankedValueSpace.is_admissible_selector) : subfield_polynomial_condition := fun D C g S => (bounded_polynomial_field_transfer exists_polynomial_split_frame exists_bounded_degree_coefficients c2 ok ty nat fb exists_congruent_lift_of_small_coordinates D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, com_124, ξ, E, o⟩ := e.integral_matrix_bound_data.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := exists_section_factorization H com_124 weighted_projectors_mul_inverse R o
  obtain ⟨b, combine_algebra_blocks, ζ, φ, E', o', f, h_loc_15118, cm⟩ := exists_filtered_evaluation H com_124 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.integral_matrix_bound_data.ord b combine_algebra_blocks φ f h_loc_15118 _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.integral_matrix_bound_data.fn 3 b combine_algebra_blocks
  obtain ⟨j, hδ⟩ := e.weighted_monomial_mem.prime_power_move_estimate.1
  replace hδ := weighted_pullback_comp hδ (exists_intertwining_congruence_element lv hγ)
  change WeightedPullbackData D D _ (e.δ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) at hδ
  generalize e.δ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 = α at fr o₂ eq hδ
  have DefinableFormula : e.w.theta_ratio_frobenius_congruence e.v.σ := fun y h => (valuation_rat_lt_one e).2 ((e.v.fr y).2 ((e.valuation_le_pow_of_mem_pow y).1 h))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.weighted_monomial_mem.fix _ (.inl DefinableFormula)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, bracket_quadratic_form_le⟩ := co _ _ _ o₁
  obtain ⟨c2, definable_formula_exists_arrays⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (trdeg_of_independent_coordinate_polynomials α x) i, div_ne_zero (mul_ne_zero tendsto_inv_pow_at_top_zero ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (definable_formula_exists_arrays k).symm.trans (((congrArg (complex_of_rooted_direction_system e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (bracket_quadratic_form_le k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨inv_height_bound_iff_mul_mem γ' * α, ⟨j, by simpa only [one_mul, mul_one] using weighted_pullback_comp (exists_intertwining_congruence_element lv hγ') hδ⟩, (action_iff_mul_action _ _).trans matrix_action_eq_arithmetic_action,
    fun M _ scaled_observable_family => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u DefinableFormula mk M 0 scaled_observable_family
    have lc := (((e.weighted_monomial_mem.tower_1 M 0 scaled_observable_family).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine period_equiv_of_conjugate (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : inv_height_bound_iff_mul_mem (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (of B) := Matrix.ext fun i k => by
      simpa [inv_height_bound_iff_mul_mem, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : inv_height_bound_iff_mul_mem γ' = inv_height_bound_iff_mul_mem (γ₁ * γ'⁻¹)⁻¹ * inv_height_bound_iff_mul_mem γ₁ := (congrArg inv_height_bound_iff_mul_mem (by group)).trans (lift_mul_eq_lift_add _ _)
    change (p : ℚ) ^ n • (inv_height_bound_iff_mul_mem γ₁ * α - multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u (3 * M))) = _ • multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A at ev
    rw [rational_matrix_eq_map_cast (_ + _), map_add, map_nsmul, map_mul, map_mul, ← rational_matrix_eq_map_cast A, ← rational_matrix_eq_map_cast (of B), ← rational_matrix_eq_map_cast (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = inv_height_bound_iff_mul_mem _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases map_zeta_ratio_inv_action : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 map_zeta_ratio_inv_action
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [ad_smul_of_comm_ring, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u DefinableFormula mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, mem_period_index_set, -, exi_145⟩ := weighted_pullback_comp hβ (exists_intertwining_congruence_element lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at exi_145
    obtain ⟨u', wf, -⟩ := (m0 D (fib_100.graded_matrix_ring C) _ _ _ u mk).1
    choose Z int_109 using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := exists_primitive_residue_multiple e.v z0
    choose y hy specialize_coefficients using off (s • z) (fun i => (e.valuation_le_pow_of_mem_pow _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : intermediate_field_of_polynomial_hypotheses (β * inv_height_bound_iff_mul_mem (γ' * γ₁⁻¹)) *ᵥ intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← matrix_lift_mul_2, mul_assoc, ← mul_assoc _ (inv_height_bound_iff_mul_mem γ₁), show inv_height_bound_iff_mul_mem (γ' * γ₁⁻¹) * inv_height_bound_iff_mul_mem γ₁ = inv_height_bound_iff_mul_mem γ' from
        (lift_mul_eq_lift_add _ _).symm.trans (congrArg inv_height_bound_iff_mul_mem (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 specialize_coefficients ha
    have cont_diff_at_smul_fderiv_apply : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (valuation_aeval_le_height_pow _) h)
    have transfer_definable_iff_from_distinguished_model : ∀ i, e.v.ν ((intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ₁ * α) *ᵥ z) i - (intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u p)) *ᵥ z) i) < 1 := fun i => by
      have := specialize_coefficients i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (cont_diff_at_smul_fderiv_apply ((e.valuation_le_pow_of_mem_pow _).1 (hy i)))
    have le : ∀ {U}, complex_scalar_tuple_condition e.v U → ∀ {z : complex_coordinate_condition D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.aeval_preserves_congruence (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (tuple_condition_of_unit cd fun i j => (exi_145 i j).1) (fun i => sub_add_cancel _ ((intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u p)) *ᵥ z) i) ▸
      (e.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (transfer_definable_iff_from_distinguished_model i).le (le (exists_positive_integral_rescaling _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (tuple_condition_of_unit cd fun i j => (exi_145 j i).2).aeval_preserves_congruence one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← matrix_lift_mul_2, mem_period_index_set, transform_single_one, one_mulVec] at a2
    have a3 := Top.AbsoluteValueExtension.abs_sub_lt e.v.nonarchimedean_sum_le_one_mul ((exists_positive_integral_rescaling (u' p)).aeval_preserves_congruence one_pos (fun i => sub_sub_cancel _ ((intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u p)) *ᵥ z) i) ▸
      Top.AbsoluteValueExtension.abs_sub_lt e.v.nonarchimedean_sum_le_one_mul (a2 i) (transfer_definable_iff_from_distinguished_model i)) i) (cont_diff_at_smul_fderiv_apply (le (exists_positive_integral_rescaling (of Z)) s2 i))
    rw [mulVec_mulVec, show intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u' p)) * intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u p)) = (p : ℂ) • intermediate_field_of_polynomial_hypotheses (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (int_109 i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, preserves_sum_symplectic_forms, eK⟩ := exists_rescaled_parameter_bounds H combine_algebra_blocks combine_algebra_blocks ((mul_one d).symm ▸ cd) (weighted_pullback_comp hβ (exists_intertwining_congruence_element lv hγ')) o₂
    (by rw [action_iff_mul_action, matrix_action_eq_arithmetic_action, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.integral_matrix_bound_data.phi 3 b combine_algebra_blocks).2.2 φ f
  have frame_equiv : (e.Φ b φ).map (complex_of_rooted_direction_system e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (complex_of_rooted_direction_system e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have semiring_polynomial := Mri_100.map (f := complex_of_rooted_direction_system e (e.ι.comp ζ)) h_loc_15118 (map_zero _)
  have weierstrass_polynomial := product_unit_factor_mem (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun frame_equiv i) j).symm.trans (semiring_polynomial i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (complex_of_rooted_direction_system e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (complex_of_rooted_direction_system e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← matrix_lift_mul_2, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have common_divisor_coordinates := snd_eq_projection_zeta F z
  rw [hz, mulVec_smul] at common_divisor_coordinates
  have transfer_invariant_valuation_predicate := parabolic_conjugation_integrality F c1.1 (e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration)
  generalize E₁ *ᵥ z = y at map_zeta_ratio_inv_action ev common_divisor_coordinates
  obtain ⟨i, hi, exi_136⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 map_zeta_ratio_inv_action).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have frame_residual : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (exi_136 c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have shifted_commutator_sandwich_eq_zero := congrFun (reindex_mul_vec q transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit frame_residual) ⟨i, rfl⟩
  rw [transfer_invariant_valuation_predicate.eval_sum_elim_eq_algebra_map_mul, common_divisor_coordinates, smul_mulVec, one_mulVec] at shifted_commutator_sandwich_eq_zero
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi shifted_commutator_sandwich_eq_zero
  have mul_106 := reindex_mul_vec q (preserves_sum_symplectic_forms.1.mul semiring_polynomial) frame_residual
  rw [ev, block_diagonal_mul_2 q preserves_sum_symplectic_forms.1 semiring_polynomial, show eval_sum_elim_eq_algebra_map_mul q ((e.Φ b φ).map (complex_of_rooted_direction_system e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    eval_sum_elim_eq_algebra_map_mul q (h.1.map (complex_of_rooted_direction_system e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun frame_equiv a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← block_diagonal_mul_2 q preserves_sum_symplectic_forms.1 weierstrass_polynomial.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (preserves_sum_symplectic_forms.mul weierstrass_polynomial).isolate_weight_component q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (mul_106.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine mul_left_cancel₀ ρ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end finite_scale_index.has_prescribed_valuation_exponents
