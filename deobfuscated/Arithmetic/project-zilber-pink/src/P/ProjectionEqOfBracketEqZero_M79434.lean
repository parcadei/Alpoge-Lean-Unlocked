import P.SmoothContinuityCondition_M80590
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace finite_scale_index.N.AnalyticContinuity_9
open Matrix Filter Topology finite_scale_index.IsHypersurfacePresentation NormedSpace finite_scale_index.L
open Complex hiding exp

theorem addition_formula_derivatives {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def le_iterate_succ_of_le_cube (n : ℕ) : transform_compatible n ℝ →ₗ[ℝ] Mie_100 n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem commutator_of_weight_vector {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] transform_compatible n ℝ) :
    HasStrictFDerivAt (fun z => le_iterate_succ_of_le_cube n (exp (a z))) (le_iterate_succ_of_le_cube n ∘ₗ a).toContinuousLinearMap 0 := addition_formula_derivatives a (le_iterate_succ_of_le_cube n)
theorem map_of_real_matrix_exp {n : ℕ} (A : transform_compatible n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem exists_finite_valuation_neighborhood {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] transform_compatible n ℝ)
    (b : E →ₗ[ℝ] complex_coordinate_condition n ℂ) {Φ : Mie_100 n → complex_coordinate_condition n ℂ} {g : Mie_100 n} (e1 : le_iterate_succ_of_le_cube n (exp (a 0)) = g) (ana_103 : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (le_iterate_succ_of_le_cube n (a p)) + b p = ξ) : Tendsto (fun p => le_iterate_succ_of_le_cube n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (le_iterate_succ_of_le_cube n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := commutator_of_weight_vector a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (le_iterate_succ_of_le_cube n (exp (a p))) + b p) _ 0 :=
    ((ana_103.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
include hy
theorem analytic_composition_bound : D.pm y * D.complex_structure_intertwine y = -I • D.pm y := by
  have curve_point_vanishing_of_fiber_hypotheses : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := ad_cube_eq_neg (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, curve_point_vanishing_of_fiber_hypotheses, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem ana_101 : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, analytic_composition_bound hy, smul_mul_assoc, analytic_composition_bound hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem projection_eq_of_bracket_eq_zero {s : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ} (e : exists_integral_commutator_expansion D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ block_mem_lie_algebra_iff s := by
  have exists_subst_hom_preserving_constant : ∀ u v : complex_coordinate_condition D.n ℝ, block_mem_lie_algebra_iff (u - v) = block_mem_lie_algebra_iff u - block_mem_lie_algebra_iff v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ block_mem_lie_algebra_iff v) e
  have spe_100 : block_mem_lie_algebra_iff (fun i => (ξ i).re) = ξ - I • block_mem_lie_algebra_iff fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have finite_prime_condition_of_max_valuation_diff : ∀ v, D.pm y *ᵥ block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ block_mem_lie_algebra_iff v := fun v => by
    rw [complexify_mul_vec_1, ← ad_complexification, mulVec_mulVec, ← smul_mulVec, ← analytic_composition_bound hy, complex_structure_intertwine]
  simp only [exists_integral_commutator_expansion] at e2
  rwa [finite_prime_condition_of_max_valuation_diff, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), exists_subst_hom_preserving_constant, exists_subst_hom_preserving_constant,
    mulVec_sub, mulVec_sub, finite_prime_condition_of_max_valuation_diff, spe_100, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) {x x' : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : complex_coordinate_condition D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (weighted_projectors_mul_inverse D).2.2 y hy
  have delta_le_initial_mul_pow_two := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, ana_101 hy, zero_mulVec, add_zero] at delta_le_initial_mul_pow_two
  have t : D.PeriodUniformization (D.co y x') y x := by rw [delta_le_initial_mul_pow_two]; exact (c2 x hx).2.1
  exact (a2 _ _ ((weighted_projectors_mul_inverse D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem eventually_analytic_orbit_relation (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (Z : complex_coordinate_condition D.n ℝ) {ξ : complex_coordinate_condition D.n ℂ} (h : ProductFieldAutomorphism D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, real_pair_transform_condition D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : ProductFieldAutomorphism D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [map_of_real_matrix_exp, ← ad_complexification]; exact ⟨isUnit_det_of_right_inverse (exp_mul_exp_neg _), map_exp_ad_eq_conj _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((weighted_projectors_mul_inverse D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [complexify_mul_vec_1, sub_self, mulVec_zero]⟩, t2]
end

theorem exists_column_choice_for_det_product (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (D : IsHypersurfacePresentation) (S : Submodule ℝ (complex_coordinate_condition D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, exists_integral_commutator_expansion D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, ana_103, fderiv_coordinate_map, o⟩ := mem_of_iterate_smul_relation D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × complex_coordinate_condition D.n ℂ →ₗ[ℝ] transform_compatible D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨matrix_to_derivation_polynomial D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × complex_coordinate_condition D.n ℂ →ₗ[ℝ] complex_coordinate_condition D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : le_iterate_succ_of_le_cube D.n (exp (a 0)) = (1 : transform_compatible D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := exists_finite_valuation_neighborhood a b e1 ana_103 fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show le_iterate_succ_of_le_cube D.n (ad D.L ℝ s) = ad D.L ℂ (block_mem_lie_algebra_iff s) from (ad_complexification s).symm, fderiv_coordinate_map _ rfl, ← projection_eq_of_bracket_eq_zero hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × complex_coordinate_condition D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (le_iterate_succ_of_le_cube D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact eventually_analytic_orbit_relation hy ch weighted_projectors_mul_inverse _ hp
  have z : Φ (1 : transform_compatible D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, ad_zero_2, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx index_weight
  obtain ⟨p, ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ := hx
  exact ⟨p.1, p.1.2, deformed_anticommutator, inj hy ch weighted_projectors_mul_inverse index_weight (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact cubic_parameter_bound)⟩

theorem valuation_lt_one_of_tendsto_zero : continuous_independence_condition := by
  intro ch weighted_projectors_mul_inverse mem_of_iterate_smul_relation _ D S h
  refine ⟨fun y hy ε => exists_column_choice_for_det_product ch weighted_projectors_mul_inverse mem_of_iterate_smul_relation D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [exists_column_choice_for_det_product ch weighted_projectors_mul_inverse mem_of_iterate_smul_relation D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ distinguished_field_element_1
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y distinguished_field_element_1 _ (neg_mem z) a
  rwa [e, mulVec_mulVec, ad_neg_2, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec] at this

end finite_scale_index.N.AnalyticContinuity_9
