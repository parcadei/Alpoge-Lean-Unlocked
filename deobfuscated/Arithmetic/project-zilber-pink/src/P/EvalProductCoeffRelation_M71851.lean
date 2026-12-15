import P.MatrixBoundsOfEntrywiseApprox_M52353

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.analytic_matrix_data finite_scale_index.analytic_matrix_data.AnalyticContinuity_5 Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter differential_height_family_condition)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (H : IrreducibleChartCriterion) {k w r M : ℕ} {θ θ' θ₂ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D.n ℝ} {J J₂ f f' : differential_generation_condition D}
  {x y : complex_coordinate_condition D.n ℝ} {z z' : ℂ × complex_coordinate_condition D.n ℂ} {ξ : complex_coordinate_condition D.n ℂ} {d d₂ : RationalAndLocalMatrixData D} {g e : transform_compatible D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrix_transformation_group D.n}
variable (K k θ θ' ψ J x z ξ) in
def MapComplexityBound : Prop := ∀ i, bidegree_component_1 K k (θ' · i) z =ᶠ[𝓝[D.X] x] det_rename_update_eq_update_row k ψ J (bidegree_component_1 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def int_102 : Prop := ∃ (d : RationalAndLocalMatrixData D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.theta_pair_condition d k θ θ' ∧ CompatibleTorsionAction K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ MapComplexityBound K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : complex_coordinate_condition D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.killing_det_ne_zero (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, is_transcendence_basis_sum_elim a, map_sum, ← is_transcendence_basis_sum_elim a]; simp [dotProduct, mul_comm]⟩
theorem faithful_killing_representation {w : complex_coordinate_condition D.n R} (h : ∀ a, w ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem eq_zero_of_orthogonal_brackets (l : complex_coordinate_condition D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : complex_coordinate_condition D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.dot_killing_mul_vec_eq_trace_2, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.ad_mul_vec_eq_neg_swap, faithful_killing_representation (w := ad D.L R u *ᵥ w) fun v => by rw [L.ad_skew_adjoint, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem sum_eval_partial_derivatives {V : Submodule ℝ (complex_coordinate_condition r ℝ)} {A : transform_compatible r ℝ} {x : complex_coordinate_condition r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (MatrixNorms.has_deriv_at_linear_exp_action A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem smooth_mollifier_commutator_deriv_bound (A B : transform_compatible r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem local_parameter_eq_complexification (γ : matrix_transformation_group D.n) : local_parameter D γ = (L.exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem exists_spanning_families_of_power_bound {A B : transform_compatible D.n ℂ} (h : Aᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * B) (u v : complex_coordinate_condition D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem eval_product_coeff_relation (contract_wedge : admissible_transform D e) (v : complex_coordinate_condition D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← smooth_mollifier_commutator_deriv_bound, MatrixNorms.sq_le_sum_norm_pow_sq contract_wedge, sub_self]
theorem vanish_of_mul_vec_eq_zero (contract_wedge : admissible_transform D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := MatrixNorms.block_matrix_complexity_bound contract_wedge
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [analytic_transform_apply]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [scaling_eq_zero_of_mul_vec_eq_zero K (by rw [holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply, show D.complex_structure_intertwine D.y₀ *ᵥ u = 0 by rw [IsHypersurfacePresentation.complex_structure_intertwine, ← MatrixNorms.map_mul_vec_fixed contract_wedge exists_bounded_polynomial_coefficients, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show local_component_lifting D u = (D.exi_101 D.y₀ * ad D.L ℂ u).trace from rfl, ← MatrixNorms.corrected_block_intertwines_1 contract_wedge exists_bounded_polynomial_coefficients, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.ad_zero_2]
  simp
include H
theorem vanishing_of_torsion_vanishing (contract_wedge : admissible_transform D e) (hy : y ∈ D.X) {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (a : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ v ∈ W, local_parameter D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : complex_coordinate_condition D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  let S : Submodule ℝ (transform_compatible D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : derivation_residue_set U ≤ S.comap (L.matrix_to_derivation_polynomial D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.ad_rat_cast_2 x)).mpr (Submodule.span_induction (p := fun A _ => exists_positive_trace_ratio A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ - 1)).map ofReal = local_parameter D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem, local_parameter, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.matrix_to_derivation_polynomial D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    eq_zero_of_orthogonal_brackets l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (derivation_residue_set U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => sum_eval_partial_derivatives (V := derivation_residue_set U) fun t => ?_) (contract_wedge.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.ad_smul_of_comm_ring, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.exp_ad_mem _ m)).2 (u.ge m).2
      · erw [← L.ad_complexification, mulVec_mulVec, ← (MatrixNorms.block_matrix_complexity_bound contract_wedge).ad, ← L.complexify_mul_vec_1, MatrixNorms.val contract_wedge (zero_mem _) (by rw [sub_zero]; exact MatrixNorms.FiniteReductionBounds.exists_integral_commutator_expansion (contract_wedge.2 v).2 Z)]
        rw [L.ad_complexification, L.ad_zero_2]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.ad_skew_adjoint, p _ (L.ad_complexification (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := faithful_killing_representation fun a => (exists_spanning_families_of_power_bound (transpose_pairing_intertwines y) w a).trans (p _ (b a))
      simpa [IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, sq, IsHypersurfacePresentation.complex_structure_intertwine, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (eval_product_coeff_relation contract_wedge v)), ← exists_spanning_families_of_power_bound (MatrixNorms.block_matrix_complexity_bound contract_wedge).scaled_mul_mem_filtration, this]
  simp
variable (B : AnalyticParametrization 3 k θ)
include B
theorem analytic_at_theta_coordinate (hx : x ∈ D.X) (i : Fin r) : analytic_at_point D (θ · i) x := integral_of_derivation_valuation_bounds H (B.2.2.1 i).1 hx
theorem alg_100 (j : K.theta_pair_condition d k θ θ') (l : CompatibleTorsionAction K k θ θ' ψ J d.y') (j₂ : K.theta_pair_condition d₂ k θ θ₂) (l₂ : CompatibleTorsionAction K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : ψ₂ d₂.y' = arithmeticAction_1 γ (ψ d.y')) (p : MapComplexityBound K k θ θ₂ ψ₂ J₂ d₂.y' z (local_parameter D γ *ᵥ ξ)) : ∃ z', MapComplexityBound K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have bounded_relation_complexity_of_section_coordinate := analytic_matrix_data.K.lift_satisfies_family_condition H.cn m
  have fγ : ∀ u ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) u ^ k ≠ 0 ∧ θ (arithmeticAction_1 γ u) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion H.cn (admissible_of_mem_level m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (homogeneous_elimination_descends d.σ (homogeneous_elimination_trans (homogeneous_elimination_symm (homogeneous_elimination_trans l.exists_bounded_integral_realization (PolynomialExpansion_8.elimination_of_theta_pair H.jacobian_matrix_identity j)))
    (homogeneous_elimination_trans ⟨_, fγ _ l.pow_mul_mem_of_span_mul_le⟩ (homogeneous_elimination_trans (e ▸ l₂.exists_bounded_integral_realization) (s ▸ PolynomialExpansion_8.elimination_of_theta_pair H.jacobian_matrix_identity j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, le_one_sub_inv_mul⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := PolynomialExpansion_8.eventually_analytic_orbit_relation (K := K) H.complex_of_rooted_direction_system H.jacobian_matrix_identity d o d.ok.1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -, -, -, u4⟩ := (H.jacobian_matrix_identity D K a).2.2.2.2.2.2.2.1 n (power_growth_estimate_of_le_pow.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, le_mul_pow_succ_of_div_le⟩ := (H.jacobian_matrix_identity D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (triple_sub_one_mul_eq_zero.trans polynomial_bound_by_sixth_power).symm)
  have j₃ : K.theta_pair_condition v k θ' θ₂ := fun i => le_mul_pow_succ_of_div_le _ _ _ _ (u4 _ _ _ _ ((le_one_sub_inv_mul _ _ _).1 (j i)) (PolynomialExpansion_8.relation_congr_on H.jacobian_matrix_identity (eight_mul_sq_le_add_three_cube k _ (analytic_at_theta_coordinate H B (e' ▸ d₂.ok.1) i))
    (fun _ => PolynomialExpansion_8.exists_level_multiple_for_transform H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.jacobian_matrix_identity D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.jacobian_matrix_identity D K v).2.1.2 z
  rw [v2, mem_subfield_of_algebraic_sequence, a2, v3] at t q
  have T : Tendsto (aeval_preserves_congruence D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.complex_of_rooted_direction_system D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, def_101, ist_100⟩ := (H.zero_free_polydisc_iff_ring_bifiltration D K 3 k r θ three_pos dvd_rfl B _ l₂.pow_mul_mem_of_span_mul_le).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.mab_100 H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (bidegree_component_pairing H (j₃ i))).2, T (l₂.uniform_bound_of_projective_generators H def_101), l.uniform_bound_of_projective_generators H (action_tendsto_within bounded_relation_complexity_of_section_coordinate l.pow_mul_mem_of_span_mul_le (e ▸ def_101 :))] with y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460 h_loc_14151 h_loc_15686
  have c : θ' y = (K.lam v ^ k * J₂ (aeval_preserves_congruence D v.h y) ^ k / D.automorphy_factor_pow_ne_zero_and_continuous v.h y ^ k) • θ (ψ₂ (aeval_preserves_congruence D v.h y)) := funext fun i => (distinguished_value_2 i).trans (by
    simp only [exists_homogeneous_block_restriction, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le
  have h := (mixed_anticommutator_eq_scaled_delta.e.self_of_nhdsWithin mixed_anticommutator_eq_scaled_delta.m).2
  have r : ψ₂ (aeval_preserves_congruence D v.h y) = arithmeticAction_1 γ (ψ y) :=
    ist_100 _ h_loc_14151 _ h_loc_15686 (homogeneous_elimination_trans (homogeneous_elimination_of_smul_1 (h ▸ smul_ne_zero (pow_ne_zero k mixed_anticommutator_eq_scaled_delta.n) n) c) (homogeneous_elimination_trans (homogeneous_elimination_symm mixed_anticommutator_eq_scaled_delta.exists_bounded_integral_realization) ⟨_, fγ _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le⟩))
  rw [r, (fγ _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le).2, h, smul_smul] at c
  have w := ((component_eventually_eq (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (analytic_matrix_data.K.height_estimate_transform γ) _).symm.trans
    (PolynomialExpansion_8.exists_level_multiple_for_transform H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le).symm.trans (bidegree_component_transformation H bounded_relation_complexity_of_section_coordinate mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le (analytic_at_theta_coordinate H B (bounded_relation_complexity_of_section_coordinate.2 _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le) i))
  rw [← local_parameter_eq_complexification, ← analytic_matrix_data.K.height_estimate_transform] at w
  rw [h_loc_9460, det_rename_update_eq_update_row, smul_left_injective ℂ n c, w]
  simp only [exists_homogeneous_block_restriction, Pi.smul_apply, smul_eq_mul, h_le_4472, det_rename_update_eq_update_row, r, analytic_on_complex_ball.height_estimate_of_quartic_duplication]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le).1]
  ring
theorem int_102.reindex_bounded_family (p : int_102 K k θ (ψ d.y') ξ d.σ) (j : K.theta_pair_condition d k θ θ') (l : CompatibleTorsionAction K k θ θ' ψ J d.y') : ∃ z, MapComplexityBound K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  alg_100 H B j l b c a (one_mem _) (e.trans (analytic_on_complex_ball.P.one_matrix_action _).symm) (by rwa [show local_parameter D 1 = 1 from L.matrix_lift_one, one_mulVec])
variable (S : conjugate_coordinate_condition_1 d.σ θ)
include S
theorem definable_exists_bounded_degree (hx : x ∈ D.X) : ∃ (c : RationalAndLocalMatrixData D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.theta_pair_condition c k θ θ' ∧ CompatibleTorsionAction K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ ((H.weighted_projectors_mul_inverse D).1 _ (((H.weighted_projectors_mul_inverse D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.jacobian_matrix_identity D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := eventually_common_zero_condition (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem eventually_mem_span_over_subring (hx : x ∈ D.X) (hy : y ∈ D.X) : int_102 K k θ x ξ d.σ → int_102 K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => int_102 K k θ x ξ d.σ → int_102 K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := definable_exists_bounded_degree (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, lift_compatibility_of_intertwining⟩, -⟩ := H.auxiliary_polynomial_substitution_1 D K _ _ _ B
  obtain ⟨G, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := lift_compatibility_of_intertwining _ c.ok.1
  choose G' determinant_bounds_of_local_subgroups using fun a b => (H.transfer_definable_iff_from_distinguished_model D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G level_subgroup_of_matrix_and_polynomial) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (transform_germ_unique H (determinant_bounds_of_local_subgroups a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => polynomial_bound_of_joint_filtration ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.jacobian_matrix_identity D K c).2.2.2.1 _ _ _ (determinant_bounds_of_local_subgroups a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := o097893 H l.m (((l.mab_100 H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (transform_germ_unique H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, MapComplexityBound K k θ θ' ψ J x z ξ → MapComplexityBound K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (def_101 y m').2 ((H.it D _).2.2 _ _ def_101 ist_100 (fun u v => ⟨analytic_bidegree_component H (def_101 u v).1 ((o v).2.1 i),
      (o v).1.1.integral_of_derivation_valuation_bounds (analytic_bidegree_component H (o v).1.1.pow_mul_mem_of_span_mul_le (analytic_at_theta_coordinate H B (o v).1.1.pow_mul_mem_of_span_mul_le i))⟩) x m (p i))
  filter_upwards [l.exists_finite_valuation_neighborhood (l.inj (analytic_at_theta_coordinate H B hx) ((period_matrix_dot_product H three_pos dvd_rfl B c.ok.1).exists_alg_equiv_of_fixed_values H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((countable_field_growth_estimate l.m 1).eventually (def_101 _ matrix_criterion_of_valuation_reduction).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.pow_mul_mem_of_span_mul_le).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G level_subgroup_of_matrix_and_polynomial) j determinant_bounds_of_local_subgroups def_101 ist_100 matrix_criterion_of_valuation_reduction
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (homogeneous_elimination_symm (homogeneous_elimination_trans p (o m).1.1.exists_bounded_integral_realization))
  exact ⟨fun q => (q.reindex_bounded_family H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ matrix_criterion_of_valuation_reduction _ m z q⟩,
    fun q => (int_102.reindex_bounded_family H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ matrix_criterion_of_valuation_reduction z q⟩⟩
theorem all (contract_wedge : admissible_transform D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, int_102 K k θ x (D.pm y *ᵥ v) d.σ) (j : K.theta_pair_condition d k θ θ')
    (l : CompatibleTorsionAction K k θ θ' ψ J d.y') (ξ : complex_coordinate_condition D.n ℂ) : ∃ z, MapComplexityBound K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, MapComplexityBound K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [det_rename_update_eq_update_row, bidegree_component_1, exists_monic_division_degree_bound, vanish_of_mul_vec_eq_zero contract_wedge u, map_zero, mul_zero]⟩
  refine vanishing_of_torsion_vanishing H contract_wedge hy (W := .ofLinearComb {ξ | ∃ z, MapComplexityBound K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (eventually_mem_span_over_subring H B S hx l.pow_mul_mem_of_span_mul_le (h v)).reindex_bounded_family H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (bidegree_component_smul_add (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (bidegree_component_smul_add H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, det_rename_update_eq_update_row, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [det_rename_update_eq_update_row, bidegree_component_1, exists_monic_division_degree_bound, show ∀ p, K.V 0 p = 0 from vanish_of_mul_vec_eq_zero contract_wedge (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := eventually_mem_span_over_subring H B S l.pow_mul_mem_of_span_mul_le (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (admissible_of_mem_level (inv_mem m)) l.pow_mul_mem_of_span_mul_le) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact alg_100 H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show local_parameter D _ * local_parameter D _ = 1 from (L.lift_mul_inv_and_inv_mul γ).2, one_mulVec])
end

end PolynomialMethods.AdjointGeneratingTriple.Pol_101
