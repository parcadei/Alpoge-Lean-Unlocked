import P.PolynomialExpressionBoundMapOfMonomial_M70628
import P.FormalPointLift_M42851
import P.ExistsAnalyticInverseAdd_M72294

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology
variable {D : IsHypersurfacePresentation} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ}
  {Z Z' a : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l} {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ}

theorem polynomial_subspace_neg (h : wit_100 s.H s.μ Λ Z) : wit_100 s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem low_add (h : wit_100 s.H s.μ Λ Z) (k : wit_100 s.H s.μ Λ Z') : wit_100 s.H s.μ Λ (Z + Z') :=
  valuation_tuple_equivalent.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem mul_vec_mem_growth_locus (h : GermExpressionBound s.H Λ q) (k : a ∈ growth_coordinate_locus s Λ) : q *ᵥ a ∈ growth_coordinate_locus s Λ := 
  show valuation_tuple_equivalent s.H Λ (q *ᵥ a) from h.aeval_preserves_congruence (show valuation_tuple_equivalent s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem polynomial_subspace_lie_transform (k : a ∈ growth_coordinate_locus s Λ) : wit_100 s.H s.μ Λ (lie_coordinate_transform s.H s.μ ℂ *ᵥ a) :=
  polynomial_subspace_of_fixed_transform (by rw [mulVec_mulVec, int_102]) (mul_vec_mem_growth_locus (diagonal_germ_bound Λ.zero_mem _) k)
theorem mem_automorphy_submodule_iff : automorphy_factor_submodule s Λ a ↔ ∀ Z, wit_100 s.H s.μ Λ Z → lie_coordinate_transform s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ growth_coordinate_locus s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [lie_coordinate_transform, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem automorphy_submodule_mul_vec (h : valuation_transform_condition s.H Λ q) (f : RingBifiltration s.H s.μ q) (k : automorphy_factor_submodule s Λ a) : automorphy_factor_submodule s Λ (q *ᵥ a) := mem_automorphy_submodule_iff.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((is_polynomial_map.analytic_at_matrix_of.smul (-1)).ex (.const (q *ᵥ a))).polynomial_expression_bound_map_of_monomials (lie_coordinate_transform s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ eventually_is_unit_of_is_unit
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((continuous_ex_1.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, exists_separating_vanishing_polynomial, one_mul] using (g_of_lefschetz_and_symmetric_operators s).bifiltration_bound_is_unit h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg (polynomial_subspace_smul_1 l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (g_of_lefschetz_and_symmetric_operators s).exi_138 b u
  have := polynomial_subspace_lie_transform (mul_vec_mem_growth_locus (siegel_arithmetic_action_mul b ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace w)).2 (mem_automorphy_submodule_iff.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_absorb.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (exp_ad_cube_zero_inverse (ad_cube_eq_zero w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem polynomial_subspace_unique (p : ZeroFreePolydisc s E Z x) (p' : ZeroFreePolydisc s E Z' x) (l : wit_100 s.H s.μ ⊤ Z) (l' : wit_100 s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := exists_filtered_automorphism (zero_free_translate_iff.2 p) (zero_free_translate_iff.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := zero_free_polydisc_zero_iff.1 (zero_free_translate_iff.2 p)
  have := (g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_vec_eq_zero_1 f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (g_of_lefschetz_and_symmetric_operators s).determinant_product_equations_add (low_add (polynomial_subspace_neg l') l) (polynomial_subspace_neg l), add_neg_cancel_right])
  rwa [← h.eval_sum_smul_basis (g_of_lefschetz_and_symmetric_operators s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.eval_sum_smul_basis, (g_of_lefschetz_and_symmetric_operators s).exp_mul_vec_eq_add (low_add (polynomial_subspace_neg l') l), mulVec_add, (g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_vec_eq_zero, zero_add, lie_transform_fixes (low_add (polynomial_subspace_neg l') l),
    neg_add_eq_zero, eq_comm] at this
theorem scalar_extension_image_eq_map : Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set U : Set (complex_coordinate_condition D.n ℝ))) = exists_uniform_bound_of_small_sq_integral U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, rational_cast_mem_real_span a, rfl⟩))
theorem vector_mem_invariant_set (G : GeneralPosition_1 D U t y) {v : complex_coordinate_condition D.n ℂ} (m : v ∈ exists_uniform_bound_of_small_sq_integral U) : v ∈ invariant_eq_prod_one_sub_sq D U t y := by
  have k : ∀ (b : complex_coordinate_condition D.n ℝ) (W : Submodule ℂ (complex_coordinate_condition D.n ℂ)), (∀ u ∈ U, block_mem_lie_algebra_iff (ad D.L ℝ b *ᵥ cartier_operator_of_perfect_field u) ∈ W) → ∀ v ∈ exists_uniform_bound_of_small_sq_integral U,
      ad D.L ℂ (block_mem_lie_algebra_iff b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (block_mem_lie_algebra_iff b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_complexification, ← complexify_mul_vec_1]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])).trans (k (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) ⊥ (fun u a => by
    rw [real_ad_rat, G.2.2.1 u a]; exact funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]) v m), fun x n => ?_⟩
  have := k x _ fun u a => scalar_extension_image_eq_map.le (Submodule.subset_span ⟨_, (lie_subspace_compatibility_transfer (lie_compatible_of_small_range G.1) n).2.2 u a, rfl⟩)
  rw [scalar_extension_image_eq_map, holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem coordinate_transform_identity (p : ZeroFreePolydisc s E 0 x) (v : complex_coordinate_condition D.n ℂ) : lie_coordinate_transform s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = lie_coordinate_transform s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (lie_coordinate_transform s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨a, b⟩ := (padic_subfield_iff_matrix_identities (h.valuation_det_le_of_span m)).1 u
  rw [← lie_transform_eq.2.1, corrected_block_transform_eq, lie_transform_eq.2.2] at a
  refine ⟨by rw [pm_eq_coordinate_eval, (h.corrected_block_intertwines_1 _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_negative_projection
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [pm_eq_coordinate_eval, (h.corrected_block_intertwines_1 _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem sum_eval_partial_derivatives (A : root_lattice_data s U t y Λ E) (l : wit_100 s.H s.μ Λ Z) (p : ZeroFreePolydisc s E Z x) (n : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) (b : complex_coordinate_condition D.n ℂ) :
    D.pm x *ᵥ b ∈ exists_uniform_bound_of_small_sq_integral U ↔ lie_coordinate_transform s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ growth_coordinate_locus s Λ := by
  have k := coordinate_transform_identity (zero_free_translate_iff.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (polynomial_subspace_lie_transform (mul_vec_mem_growth_locus ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg l)).2 (A.2.2.le ⟨_, vector_mem_invariant_set A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (mul_vec_mem_growth_locus ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (g_of_lefschetz_and_symmetric_operators s).ex_mul_ex_eq_one_of_add_eq_zero l, one_mulVec,
      mulVec_mulVec _ (lie_coordinate_transform _ _ _) (lie_coordinate_transform _ _ _), int_102, sub_self])))]
  exact scalar_extension_image_eq_map.le (g.2 x n)
theorem analytic_condition_mul_degree (A : root_lattice_data s U t y Λ E) (h : valuation_transform_condition s.H Λ q) (f : RingBifiltration s.H s.μ q) : root_lattice_data s U t y Λ (q * E) :=
  ⟨A.1, zero_free_polydisc_of_bifiltration A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    mul_vec_mem_growth_locus h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (mul_vec_mem_growth_locus (eval_fixed_of_mem h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (analytic_at_det_of_entries h), one_mulVec]⟩⟩
theorem weighted_monomial_mem (p : ZeroFreePolydisc s E 0 y) : ∃ n, wit_100 s.H (-s.μ) ⊤ n ∧ RingBifiltration s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ annihilate_creation_prod_of_vanish s = E *ᵥ block_mem_lie_algebra_iff y ∧
    n = -I • (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y) := by
  have u := (zero_free_polydisc_zero_iff.1 p).2.2
  have l : wit_100 s.H (-s.μ) ⊤ (-I • (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y)) := fun i e => polynomial_subspace_of_fixed_transform (Λ := ⊤) (exists_alg_hom_of_relations.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (annihilate_creation_prod_of_vanish s - E *ᵥ block_mem_lie_algebra_iff y)) *ᵥ annihilate_creation_prod_of_vanish s = E *ᵥ block_mem_lie_algebra_iff y := by
    have w := u.wt lie_transform_eq.1
    generalize annihilate_creation_prod_of_vanish s = c at w ⊢
    rw [corrected_block_apply, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ block_mem_lie_algebra_iff y)) *ᵥ c = -(c - E *ᵥ block_mem_lie_algebra_iff y) := by
      rw [ad_mul_vec_eq_neg_swap, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, ad_smul_of_comm_ring, smul_mulVec,
      ad_mul_vec_self_1, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (g_of_lefschetz_and_symmetric_operators s).exi_106.extension_condition_of_polynomial_subspace l
  exact ⟨_, l, (bifiltration_iff_displacement_condition a.1.2 (mul_nonsing_inv _ (analytic_at_det_of_entries a))).2 (e.symm ▸ u), e, rfl⟩
theorem exists_chart_for_parameter_fiber (ch : N.analytic_matrix_condition_17) (p : ZeroFreePolydisc s E 0 y) (e : E *ᵥ block_mem_lie_algebra_iff y = annihilate_creation_prod_of_vanish s) (m : x ∈ D.X) :
    wit_100 s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ ZeroFreePolydisc s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := zero_free_polydisc_zero_iff.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : wit_100 s.H s.μ ⊤ (E *ᵥ D.co y x) := polynomial_subspace_of_fixed_transform (by
    rw [← lie_transform_eq.2.2, ← e, ← (h.corrected_block_intertwines_1 _ _).2, ← pm_eq_coordinate_eval, c1]) fun _ _ => trivial
  refine ⟨l, (h.real_pair_transform_of_vanishing u k (exp_ad_cube_zero_inverse (ad_cube_eq_zero l)).1 (exp_ad_cube_zero_inverse (ad_cube_eq_zero l)).2).2 ?_⟩
  rw [N.real_pair_transform_condition, exists_polynomial_lift_of_coeff_mem, h.matrix_transform_bound_mono_1 k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ block_mem_lie_algebra_iff y by
    simp only [ex, IsHypersurfacePresentation.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.matrix_transform_bound_mono_1 k]
  exact c2
theorem exists_extension_matrix_data (ch : N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (A : root_lattice_data s U t y Λ E) : ∃ k, valuation_transform_condition s.H Λ k ∧ RingBifiltration s.H s.μ k ∧ (k * E) *ᵥ block_mem_lie_algebra_iff y = annihilate_creation_prod_of_vanish s ∧
    ∀ x ∈ D.X, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ↔ wit_100 s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := weighted_monomial_mem A.2.1
  have n1 : valuation_tuple_equivalent s.H Λ (g_of_lefschetz_and_symmetric_operators s).h := fun i b => (show s.H.wt i = 0 from (g_of_lefschetz_and_symmetric_operators s).valuation_tuple_equiv_zero i b) ▸ Λ.zero_mem
  have power_growth_estimate_of_le_pow : valuation_tuple_equivalent s.H Λ (E *ᵥ block_mem_lie_algebra_iff y) := A.2.2.le ⟨_, vector_mem_invariant_set A.1 (scalar_extension_image_eq_map.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have polynomial_bound_by_sixth_power : valuation_tuple_equivalent s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add power_growth_estimate_of_le_pow.exi_106).smul _
  have a := (g_of_lefschetz_and_symmetric_operators s).exi_106.extension_condition_of_polynomial_subspace (Λ := Λ) fun i b => ⟨(l i b).1, polynomial_bound_by_sixth_power i b⟩
  have B := analytic_condition_mul_degree A (eval_fixed_of_mem a) (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ block_mem_lie_algebra_iff y = annihilate_creation_prod_of_vanish s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (analytic_at_det_of_entries a), one_mulVec]
  refine ⟨_, eval_fixed_of_mem a, exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := sum_eval_partial_derivatives B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, exists_separating_vanishing_polynomial, one_mulVec, lie_transform_fixes (exists_chart_for_parameter_fiber ch B.2.1 c m).1] at w
  rw [(count_le_succ_height_mul_pi D U y (lie_compatible_of_small_range A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((exists_chart_for_parameter_fiber ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def coordinate_sublattice_1 : Submodule ℂ (complex_coordinate_condition s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem mem_coordinate_sublattice_iff : Z ∈ coordinate_sublattice_1 s Λ ↔ wit_100 s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem analytic_bound_of_commutator_expansion (ch : N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_integral_commutator_expansion : polynomial_valuation_test_1) : local_bounded_lie_filtration_condition := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := exists_extension_matrix_data ch count_le_succ_height_mul_pi A
  have B := analytic_condition_mul_degree A a f
  have o := lie_compatible_of_small_range A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((eventually_is_unit_of_is_unit (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((continuous_ex_1.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => one_le_valuation_of_integral_ratios (siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact zero_free_translate_iff.2 (exists_chart_for_parameter_fiber ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := exists_integral_commutator_expansion D s E y A.2.1 Λ 0 U y o fun Z v l b => (convex_parametrization_of_bifiltration (E := k * E) (eval_fixed_of_mem a) (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (polynomial_subspace_unique e (exists_chart_for_parameter_fiber ch B.2.1 c e.1).2 (polynomial_subspace_top d) (exists_chart_for_parameter_fiber ch B.2.1 c e.1).1 ▸ d), (analytic_on_complex_ball.P.one_matrix_action _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((mem_congruence_image_iff.1 g).2 i j)))
    simpa only [analytic_on_complex_ball.P.one_matrix_action, Set.image_id'] using h
  · have z := sum_eval_partial_derivatives A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, exists_separating_vanishing_polynomial, one_mulVec] at z
    rw [← (count_le_succ_height_mul_pi D U y o).2.2.2.2.2.2.1, show det_linear_evaluations_eq_det_mul_det s Λ = Module.finrank ℂ (coordinate_sublattice_1 s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((lie_coordinate_transform s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := coordinate_sublattice_1 s Λ)
      fun v b => mem_coordinate_sublattice_iff.2 (polynomial_subspace_lie_transform (A.2.2.le ⟨v, vector_mem_invariant_set A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((coordinate_transform_identity A.2.1 v).2 ((coordinate_transform_identity A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (mem_coordinate_sublattice_iff.1 l i e).2
    exact ⟨⟨_, scalar_extension_image_eq_map.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((coordinate_transform_identity A.2.1 b).1.trans (lie_transform_fixes (mem_coordinate_sublattice_iff.1 l)))⟩
  simpa only [polynomial_subspace_unique (exists_chart_for_parameter_fiber ch B.2.1 c m).2 B.2.1 (exists_chart_for_parameter_fiber ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, exists_separating_vanishing_polynomial, one_mul]
    using (g_of_lefschetz_and_symmetric_operators s).bifiltration_bound_is_unit a f

theorem subfield_of_nondegenerate_trace (ch : N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : mem_growth_locus_iff_ad_zero_and_automorphy := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := exists_extension_matrix_data ch count_le_succ_height_mul_pi A
  have B := analytic_condition_mul_degree A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := zero_free_polydisc_zero_iff.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => mul_vec_mem_growth_locus ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => scalar_extension_image_eq_map.ge ((sum_eval_partial_derivatives B ((w x m.1).1 m) (exists_chart_for_parameter_fiber ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.eval_sum_smul_basis a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.complex_linear_part_basis, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.eval_sum_smul_basis]
  exact mem_automorphy_submodule_iff.1 (automorphy_submodule_mul_vec b f n) _ ((w x m.1).1 m)
theorem is_polynomial_map.det {N n : ℕ} {ι : Type} {M : complex_coordinate_condition N ℂ → ι → transform_compatible n ℂ} (h : ∀ i a, is_polynomial_map (M · i a)) : is_polynomial_map fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem polynomial_subspace_action (l : wit_100 s.H s.μ Λ Z) : (exists_computable_bound s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ lie_coordinate_transform s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (g_of_lefschetz_and_symmetric_operators s).h =
    (exists_computable_bound s.H s.μ q).adjugate *ᵥ lie_coordinate_transform s.H s.μ ℂ *ᵥ q *ᵥ (g_of_lefschetz_and_symmetric_operators s).h + (exists_computable_bound s.H s.μ q).det • -Z := by
  rw [exists_computable_bound, mul_assoc, mul_assoc, (g_of_lefschetz_and_symmetric_operators s).exists_rational_representation_matrix (polynomial_subspace_neg l), ← mul_assoc, ← exists_computable_bound, ← mulVec_mulVec, (g_of_lefschetz_and_symmetric_operators s).exp_mul_vec_eq_add (polynomial_subspace_neg l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (lie_transform_fixes (polynomial_subspace_neg l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← coordinate_transform_mul.1, ← mulVec_mulVec (-Z), lie_transform_fixes (polynomial_subspace_neg l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem polynomial_comparison_bound : matrix_vector_condition_of_zariski_density := by
  intro s Λ q T a hT exi_145 b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (complex_coordinate_condition s.s.N ℂ), ∀ z, z ∈ growth_coordinate_locus s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, wit_100 s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have derivative_transformed_section : ∀ F, is_polynomial_map F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, wit_100 s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (exi_145 P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : valuation_transform_condition s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have chart_linear_comp_eq_transition : ∀ v, is_polynomial_map fun Z => lie_coordinate_transform s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((is_polynomial_map.analytic_at_matrix_of.smul (-1)).ex (.const v)).polynomial_expression_bound_map_of_monomials (lie_coordinate_transform s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, wit_100 s.H s.μ Λ Z ∧ ∃ Z' F, wit_100 s.H s.μ Λ Z' ∧ valuation_transform_condition s.H ⊤ F ∧ RingBifiltration s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := siegel_arithmetic_action_mul (siegel_arithmetic_action_mul ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_top (polynomial_subspace_neg l'))) A) ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_top l))
    exact ⟨l, Z', _, l', eval_fixed_of_mem c, exists_nonzero_product_inv_mem f (analytic_at_det_of_entries c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (exp_ad_cube_zero_inverse (ad_cube_eq_zero l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg l')))]⟩
  have s1 := derivative_transformed_section (fun Z => (exists_computable_bound s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ lie_coordinate_transform s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (g_of_lefschetz_and_symmetric_operators s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine is_polynomial_map.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact chart_linear_comp_eq_transition _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((chart_linear_comp_eq_transition (q⁻¹ *ᵥ lie_coordinate_transform s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - lie_coordinate_transform s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, exists_computable_bound, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, polynomial_subspace_action l, (g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_vec_eq_zero_1 f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine mem_automorphy_submodule_iff.2 fun Z l => (hW _).2 (derivative_transformed_section _ (chart_linear_comp_eq_transition b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((g_of_lefschetz_and_symmetric_operators s).bifiltration_bound_is_unit c f)
  have sum_range_mul_projector : ∀ v, lie_coordinate_transform s.H s.μ ℂ *ᵥ F *ᵥ lie_coordinate_transform s.H s.μ ℂ *ᵥ v = lie_coordinate_transform s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_absorb.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, wit_100 s.H s.μ Λ V → (exists_computable_bound s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : lie_coordinate_transform s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (g_of_lefschetz_and_symmetric_operators s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion c.1.2, ← sum_range_mul_projector, ad_mul_vec_eq_neg_swap, PairedRepresentationBounds.adjoint_eq_canonical_transform, show lie_coordinate_transform s.H s.μ ℂ *ᵥ -(canonical_transform s.H s.μ ℂ *ᵥ X) = lie_coordinate_transform s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [lie_coordinate_transform, canonical_transform, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], sum_range_mul_projector, lie_transform_fixes k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (exists_computable_bound s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • lie_coordinate_transform s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (g_of_lefschetz_and_symmetric_operators s).h) by
        have := continuous_ex_1 (s := s)
        unfold exists_computable_bound; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (polynomial_subspace_neg (low_add (polynomial_subspace_smul_1 k z) (polynomial_subspace_neg l)))
      simp only [neg_neg, (g_of_lefschetz_and_symmetric_operators s).determinant_product_equations_add (polynomial_subspace_smul_1 k z) (polynomial_subspace_neg l), mul_assoc, e] at this
      rw [← mul_assoc, polynomial_subspace_action l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', ad_smul_of_comm_ring, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (g_of_lefschetz_and_symmetric_operators s).lie_transform_mul_vec_eq_zero_1 f, d]
      module)
    simpa only [zero_smul, exists_separating_vanishing_polynomial, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := polynomial_subspace_lie_transform ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (lie_coordinate_transform s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show exists_computable_bound s.H s.μ F *ᵥ
        (v - lie_coordinate_transform s.H s.μ ℂ *ᵥ v) = v - lie_coordinate_transform s.H s.μ ℂ *ᵥ v by
          simp only [exists_computable_bound, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, lie_transform_fixes g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (exists_computable_bound s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (mul_vec_mem_growth_locus ((g_of_lefschetz_and_symmetric_operators s).extension_condition_of_polynomial_subspace (polynomial_subspace_neg l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (analytic_at_det_of_entries A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← sum_range_mul_projector, mulVec_mulVec,
    mulVec_mulVec, ← coordinate_transform_mul.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (polynomial_subspace_lie_transform ((hW v).2 n)))

variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
theorem exists_zero_free_polydisc_factor {c x h} (a : EtaleSolution P c x h) : ∃ E, ZeroFreePolydisc e.toHomogeneousMonomialCircuit E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := zero_free_polydisc_of_transform (s := e.toHomogeneousMonomialCircuit) (E' := E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) ⟨m, by rwa [neg_zero, exists_separating_vanishing_polynomial, Matrix.one_mul]⟩ (exists_left_inverse_pullback k) (by
    rw [Matrix.mul_assoc, ← K.matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback k, K.transform_single_one, Matrix.mul_one])
  rw [b, ← action_iff_mul_action, inv_mul_of_weighted_pullback k, trace_one_ne_zero_of_finite_extension] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem analytic_condition_of_polynomial_data {b γ} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} (B : AnalyticParametrization P b γ) (G : GeneralPosition_1 D U t P.y) (A : witt_lift_compatible U t Λ P) : root_lattice_data e.toHomogeneousMonomialCircuit U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := exists_zero_free_polydisc_factor a
  exact ⟨G, r ▸ zero_free_polydisc_of_bifiltration o (map_aeval_matrix (Λ := ⊤) ⟨(exists_of_even_theta_bounds e.hH.1 _).product_automorphism_of_fixed_vectors m, fun _ _ _ => trivial⟩ _).1 (induced_homology_map f _), A⟩
theorem field_extension_condition_holds_1 : field_extension_condition_12 := fun _ _ gt matrix_reduction_of_auxiliary_bounds jacobian_matrix_identity mul_le_small_rpow D C g complexity_select_option => by
  obtain ⟨c₁, h, h₁⟩ := matrix_reduction_of_auxiliary_bounds D C g complexity_select_option
  obtain ⟨c₂, -, h₂⟩ := jacobian_matrix_identity D C g complexity_select_option
  obtain ⟨c₃, -, h₃⟩ := mul_le_small_rpow g.toHomogeneousMonomialCircuit
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (ad_mul_vec_eq_zero_of_mem G.1.2.2 fun z m => by rw [ad_mul_vec_eq_neg_swap, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (analytic_condition_of_polynomial_data B G A)
  refine h₃ p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end finite_scale_index.PadicLieComparison.Q
