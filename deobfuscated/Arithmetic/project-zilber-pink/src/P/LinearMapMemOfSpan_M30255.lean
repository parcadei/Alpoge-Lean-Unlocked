import P.ExistsChartForParameterFiber_M85863
import P.DerivationEqOnTranscendenceBasis_M23541
import P.AdMulResidueEqZero_M41786

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.L Filter Topology
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {a b : complex_coordinate_condition D.n ℂ}

def root_coordinate_subspace (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y : complex_coordinate_condition D.n ℝ) : Submodule ℂ (complex_coordinate_condition D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))).mulVecLin ⊓
  ⨅ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, (exists_uniform_bound_of_small_sq_integral U).comap (D.pm x).mulVecLin
theorem period_matrix_maps_into_subspace : a ∈ root_coordinate_subspace U t y ↔ ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) *ᵥ a = 0 ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, D.pm x *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U := by simp [root_coordinate_subspace]
theorem mem_root_coordinate_subspace_iff : a ∈ root_coordinate_subspace U t y ↔ a ∈ invariant_eq_prod_one_sub_sq D U t y := by
  rw [period_matrix_maps_into_subspace, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = fun i => (t i : ℂ) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], invariant_eq_prod_one_sub_sq, scalar_extension_image_eq_map, Set.mem_setOf]
theorem root_coordinate_mem (h : x ∈ derivation_residue_set U) : block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral U := scalar_extension_image_eq_map.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem linear_map_mem_of_span {M : Type} [AddCommGroup M] [Module ℂ M] (f : complex_coordinate_condition D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ derivation_residue_set U, f (block_mem_lie_algebra_iff u) ∈ W)
    (m : a ∈ exists_uniform_bound_of_small_sq_integral U) : f a ∈ W := (scalar_extension_image_eq_map.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem exists_projection_commuting_with_ad (o : D.lie_subspace_compatible U y) : ∃ π : transform_compatible D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ exists_uniform_bound_of_small_sq_integral U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ derivation_residue_set U) ∧
    ∀ u ∈ derivation_residue_set U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := exists_homogeneous_metric_data_2 o
  have P : H.CoefficientSpace.IsScaledOrthogonalProjection D (derivation_residue_set U) N _ := ⟨fib_100.InvariantSubmodule.analytic_composition_bound p, fun a _ m => fib_100.InvariantSubmodule.ana_101 p a m, pairing_radical_eq_zero o⟩
  have is_compatible_lie_extension := (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero p).ne'
  generalize SiegelGeometry.real_matrix_of_int v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ derivation_residue_set U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.exists_base_coordinates_of_galois_stable_line m, inv_smul_smul₀ is_compatible_lie_extension]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      linear_map_mem_of_span (mulVecLin _) (W := ⊥) fun u m => (complexify_mul_vec_1 _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.smooth_mollifier_commutator_deriv_bound (lie_sub_of_sub o.2.1 u m)).smul_left _)⟩
  rw [holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition v, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1] at q
  rw [holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition v]
  exact add_mem (root_coordinate_mem ((k _).1 ((holds_after_finite_extension.NaturalScalarFamilyCondition.real_part_complex_decomposition _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (root_coordinate_mem ((k _).1 ((holds_after_finite_extension.NaturalScalarFamilyCondition.imaginary_part_complex_pair _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem root_subspace_closed_under_ad (G : GeneralPosition_1 D U t y) (h : a ∈ exists_uniform_bound_of_small_sq_integral U) (k : b ∈ root_coordinate_subspace U t y) : ad D.L ℂ a *ᵥ b ∈ root_coordinate_subspace U t y := by
  refine linear_map_mem_of_span ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrix_to_derivation_polynomial D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (matrix_to_derivation_polynomial D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => eq_zero_of_pairing_zero fun w => by
    rw [dot_killing_mul_vec_eq_trace_2, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := exists_projection_commuting_with_ad (lie_compatible_of_small_range G.1)
  refine period_matrix_maps_into_subspace.2 ⟨(exists_section_derivative_matrix _ _ b).trans (by
    rw [(period_matrix_maps_into_subspace.1 (mem_root_coordinate_subspace_iff.2 (vector_mem_invariant_set G (root_coordinate_mem m)))).1, (period_matrix_maps_into_subspace.1 k).1, ad_zero_2]; simp), fun x n => ?_⟩
  have := H.ArithmeticRepresentations.derivation_eq_on_transcendence_basis (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (block_mem_lie_algebra_iff u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (block_mem_lie_algebra_iff u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← ad_complexification, show block_mem_lie_algebra_iff (s • u) = (s : ℂ) • block_mem_lie_algebra_iff u from funext fun _ => ofReal_mul _ _, ad_smul_of_comm_ring, coe_smul]
    have c : ∀ A : transform_compatible D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : transform_compatible D.n ℝ →+* transform_compatible D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := exp_mul_exp_neg (ad D.L ℂ (block_mem_lie_algebra_iff (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := map_exp_ad_eq_conj (L := D.L) (block_mem_lie_algebra_iff (s • u))
    have st := lie_sub_of_sub G.1.2.1 _ ((derivation_residue_set U).smul_mem s m)
    have q := (period_matrix_maps_into_subspace.1 k).2 _ ⟨exp_ad_mem (s • u) n.1, sub_mem (exp_mul_vec_mem_of_invariant st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [pm_eq_coordinate_eval, complexify_mul_vec_1, ← c, ← ad_complexification, g.corrected_block_apply i, algebra_transform_conjugate i',
      ← pm_eq_coordinate_eval] at q
    replace q := linear_map_mem_of_span (exp (-ad D.L ℂ (block_mem_lie_algebra_iff (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← ad_neg_2, show -block_mem_lie_algebra_iff (s • u) = block_mem_lie_algebra_iff (-(s • u)) from funext fun _ => (ofReal_neg _).symm, ad_complexification, c,
        ← complexify_mul_vec_1]
      exact root_coordinate_mem (exp_mul_vec_mem_of_invariant (lie_sub_of_sub G.1.2.1 _ (neg_mem ((derivation_residue_set U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← ad_complexification]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.exi_104 i).adjoint_matrix_eq i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← ad_mul_vec_eq_commutator] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_mem_iff] at this
theorem bracket_mem_root_coordinates (G : GeneralPosition_1 D U t y) (h : a ∈ root_coordinate_subspace U t y) (k : b ∈ root_coordinate_subspace U t y) : ad D.L ℂ a *ᵥ b ∈ root_coordinate_subspace U t y := by
  refine period_matrix_maps_into_subspace.2 ⟨(exists_section_derivative_matrix _ _ b).trans (by rw [(period_matrix_maps_into_subspace.1 h).1, (period_matrix_maps_into_subspace.1 k).1, ad_zero_2]; simp), fun x n => ?_⟩
  have h1 := (period_matrix_maps_into_subspace.1 h).2 x n
  have shifted_commutator_sandwich_eq_zero := (period_matrix_maps_into_subspace.1 k).2 x n
  have z : ∀ a, corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ (a - D.pm x *ᵥ a) = -(corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ v = corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (coordinate_condition_of_mem (connectedComponentIn_subset _ _ n.1) : valuation_two_family_condition D.L (block_mem_lie_algebra_iff x))]
    simp only [pm_eq_coordinate_eval, algebra_transform_1, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ b :=
    fun a b => by rw [ad_corrected_block_eq_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((period_matrix_maps_into_subspace.1 (root_subspace_closed_under_ad G h1 k)).2 x n) (neg_mem ((period_matrix_maps_into_subspace.1 (root_subspace_closed_under_ad G shifted_commutator_sandwich_eq_zero (sub_mem h (mem_root_coordinate_subspace_iff.2 (vector_mem_invariant_set G h1))))).2 x n))
  have norm_sub_real_le_one_add_im := z a
  have analytic_action_of_algebraic_data := z b
  rw [← mulVec_neg, ← ad_mul_vec_eq_neg_swap] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, ad_add_3, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at norm_sub_real_le_one_add_im analytic_action_of_algebraic_data w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (coordinate_condition_of_mem (connectedComponentIn_subset _ _ n.1) : valuation_two_family_condition D.L (block_mem_lie_algebra_iff x))
  simp only [← mulVec_mulVec, d, mulVec_add, norm_sub_real_le_one_add_im, analytic_action_of_algebraic_data, ad_neg_2, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [pm_eq_coordinate_eval, algebra_transform_1, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, norm_sub_real_le_one_add_im, analytic_action_of_algebraic_data, ad_neg_2, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem analytic_at_det_2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] transform_compatible n ℝ)
    (A : transform_compatible n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at.det fun i j =>
  (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem det_ne_zero_iff_ker_le {n : ℕ} {R : Type} [Field R] {π A : transform_compatible n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem eventually_exists_adjoint_slice {V : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_structure_matrix, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_mul_vec_eq_neg_swap (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_zero_2,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, ad_mul_vec_self_1, zero_add]
    exact (congrArg _ (ad_sq_eq_neg (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (exp_mul_vec_mem_of_invariant (s _ (s y m v v.2)) _ k))⟩
theorem shear_residue_pair (V : Submodule ℝ (complex_coordinate_condition D.n ℝ)) {π : transform_compatible D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have ana_103 : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    analytic_at_det_2 (LinearMap.mulRight ℝ π ∘ₗ matrix_to_derivation_polynomial D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => det_ne_zero_iff_ker_le i (c v v.2)] at h ⊢
  exact ⟨ana_103.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (ana_103.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem lie_word_functional_of_index_bounds (G : GeneralPosition_1 D U t y) : ∃ b ∈ derivation_residue_set U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (block_mem_lie_algebra_iff b) *ᵥ v = 0 → v ∈ exists_uniform_bound_of_small_sq_integral U ∧ D.complex_structure_intertwine y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := exists_projection_commuting_with_ad (lie_compatible_of_small_range G.1)
  obtain ⟨⟨m, exists_injective_matrix_extension, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := lie_sub_of_sub exists_injective_matrix_extension
  have eventually_one_le_weighted_norm_sq : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, shifted_commutator_sandwich_eq_zero, mul_106, e⟩ := (((shear_residue_pair _ i c (a := ⟨_, rational_cast_mem_real_span a1⟩) fun z e => (p z).2 (derivation_residue_set_le_iff.2
    (show (⊥ : RootCorootAxioms D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (mem_residue_set_comap.2 (by
      rw [← ad_rat_cast_2, e]; exact zero_mem _)))).2 _).and_eventually (eventually_exists_adjoint_slice m s my)).exists
  obtain ⟨⟨b, evr_100, blm_100⟩, n1, power_growth_estimate_of_le_pow⟩ := (((shear_residue_pair (derivation_residue_set U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) eventually_one_le_weighted_norm_sq * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((ad_mul_vec_eq_commutator y k).symm.trans ((congrArg _ e.2).trans ad_zero_2))) 2).neg_left) (a := ⟨y, my, ad_mul_vec_self_1 y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (shear_residue_pair (derivation_residue_set U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩) fun w q => by
    have := exp_mul_vec_mem_of_invariant (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (map_exp_ad_eq_conj v).exists_integral_commutator_expansion, q, mulVec_zero])))
    rwa [mulVec_mulVec, ad_neg_2, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → block_mem_lie_algebra_iff z ∈ exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.ker (D.complex_structure_intertwine y).mulVecLin := fun z e =>
    ⟨root_coordinate_mem ((p z).1 (power_growth_estimate_of_le_pow z e)), (holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← eventually_one_le_weighted_norm_sq, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, evr_100, blm_100, fun v q => ?_⟩
  rw [holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition v, mulVec_add, mulVec_smul, holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block, holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block] at q
  have := add_mem (r _ ((holds_after_finite_extension.NaturalScalarFamilyCondition.real_part_complex_decomposition _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((holds_after_finite_extension.NaturalScalarFamilyCondition.imaginary_part_complex_pair _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition v] at this
theorem bracket_eq_zero_of_centralizes (G : GeneralPosition_1 D U t y) (h : a ∈ exists_uniform_bound_of_small_sq_integral U) (k : ∀ u ∈ U, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) *ᵥ a = 0)
    (e : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have normalized_coordinate_ratio : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [ad_complexification, ad_rat_cast_2] at this
    simpa [mulVec, dotProduct, exists_positive_trace_ratio, ← Rat.smul_def] using this
  exact linear_map_mem_of_span ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrix_to_derivation_polynomial D.L ℂ) (U := U ⊓ D.exists_common_valuation_denominator U) (W := ⊥) (fun u m => linear_map_mem_of_span (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)).mulVecLin) (W := ⊥) (fun w r => (holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from ad_mem_of_rational_generators (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (mem_cell_iff_scaled_bounds.2 fun φ => normalized_coordinate_ratio φ _ b e)) (mem_cell_iff_scaled_bounds.2 fun φ => ⟨mem_cell_iff_scaled_bounds.1 h φ, mem_matrix_centralizer_iff.2 fun u m => normalized_coordinate_ratio φ u a (k u m)⟩)
theorem eq_zero_of_pairing_vanishes_2 (o : D.lie_subspace_compatible U y) (h : a ∈ exists_uniform_bound_of_small_sq_integral U) (k : ∀ u ∈ U, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (pairing_radical_eq_zero o _
    (rational_cast_mem_real_span (mem_cell_iff_scaled_bounds.1 h φ)) (real_pairing_zero_of_rat_pairing_zero fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ᵥ* scaled_mul_mem_filtration D.L ℂ = fun i => ((u ᵥ* scaled_mul_mem_filtration D.L ℚ) i : ℂ) from funext fun i => by
        simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, scaled_mul_mem_filtration, vecMul, dotProduct]] at this
      rw [scaled_pairing_comm, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end finite_scale_index.PadicLieComparison.Q
