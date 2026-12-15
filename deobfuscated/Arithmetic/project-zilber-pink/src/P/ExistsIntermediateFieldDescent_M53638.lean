import P.BlockMatrixCommutatorEq_M23711
import P.BoundedLatticePairs_M92253
import P.ValuationPowDegreeLeOfTotalDegreeLe_M11062
import P.LieRepresentationOfAdjointGeneration_M35830
import P.ConjugateProjectorIntertwining_M42012

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations.analytic_slice_decomposition
open Matrix Filter Topology finite_scale_index.L finite_scale_index.valuation_polynomial_data_1
open NormedSpace (exp)
open analytic_on_complex_ball (differential_height_family_condition)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem transcendental_second_coordinate {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem exp_double_mem_of_cayley_germ {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact transcendental_second_coordinate cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : IntegralLieBracket n} {R S : Type} [CommRing R] [CommRing S] {A : transform_compatible n R}
def exists_residue_unit_generator (A : transform_compatible n R) : transform_compatible n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def ad_nested_bracket_vanishes : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem valuation_bound_of_canonical_data (τ : R →+* S) (v : complex_coordinate_condition n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem ad_nested_bracket_vanishes.exi_145 (h : ad_nested_bracket_vanishes L S) (τ : R →+* S) (i : Function.Injective τ) : ad_nested_bracket_vanishes L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : complex_coordinate_condition n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [valuation_bound_of_canonical_data]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem one_sub_mul_cayley (u : IsUnit (1 - A).det) : (1 - A) * exists_residue_unit_generator A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem mul_left_cancel_of_det_is_unit (u : IsUnit (1 - A).det) {B C : transform_compatible n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem transform_mul_neg (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : exists_residue_unit_generator A * exists_residue_unit_generator (-A) = 1 := mul_left_cancel_of_det_is_unit u (by
  rw [← mul_assoc, one_sub_mul_cayley u, ← sub_neg_eq_add, one_sub_mul_cayley u', mul_one, sub_eq_add_neg])
theorem commute_inv_one_sub_ad (u : IsUnit (1 - A).det) {B : transform_compatible n R} (h : B * A = A * B) : exists_residue_unit_generator A * B = B * exists_residue_unit_generator A := mul_left_cancel_of_det_is_unit u (by
  rw [← mul_assoc, one_sub_mul_cayley u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, one_sub_mul_cayley u, add_mul, mul_add, h, one_mul, mul_one])
theorem det_one_sub_map (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem map_auxiliary_matrix (u : IsUnit (1 - A).det) (τ : R →+* S) : (exists_residue_unit_generator A).map τ = exists_residue_unit_generator (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := det_one_sub_map τ ▸ u.map τ
  have := congrArg τ.mapMatrix (one_sub_mul_cayley u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact mul_left_cancel_of_det_is_unit u' (this.trans (one_sub_mul_cayley u').symm)
theorem cayley_lie_automorphism (h : ad_nested_bracket_vanishes L R) {x : complex_coordinate_condition n R} (u : IsUnit (1 - ad L R x).det) : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (exists_residue_unit_generator (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : exists_residue_unit_generator (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (commute_inv_one_sub_ad u (by noncomm_ring)).trans (one_sub_mul_cayley u)
  refine mul_left_cancel_of_det_is_unit u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, one_sub_mul_cayley u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, ad_add_3, ad_sub_1, mulVec_add, mulVec_sub, h x a b]
  rw [exists_section_derivative_matrix x a b]
  abel
end

theorem continuous_on_encoding_mul_vec {n : ℕ} {A : transform_compatible n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt exists_residue_unit_generator A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem exp_double_mem_of_local_generator {n : ℕ} {C : Submonoid (transform_compatible n ℝ)} (cl : IsClosed (C : Set (transform_compatible n ℝ))) {A : transform_compatible n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, exists_residue_unit_generator (t • A) ∈ C) : exp (A + A) ∈ C := exp_double_mem_of_cayley_germ cl (by simpa only [exists_residue_unit_generator, nonsing_inv_eq_ringInverse] using m)

theorem exists_linear_map_of_period_uniformization (gp : polynomial_differentiation_condition_1.prime_power_residue_ring) {D : IsHypersurfacePresentation} (h : ad_nested_bracket_vanishes D.L ℂ) (S : Submonoid (transform_compatible D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    integral_matrix_polynomial_bound.WeightedPullbackData D D d (exists_residue_unit_generator (ad D.L ℚ x)) → (exists_residue_unit_generator (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : complex_coordinate_condition D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (transform_compatible D.n ℝ)) := by
  have hr := h.exi_145 Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.exi_145 (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
  have polynomial_family_relation_of_det_bound : ∀ {p : complex_coordinate_condition D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [ad_zero_2])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, differential_height_family_condition D (exists_residue_unit_generator (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => exists_residue_unit_generator (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.ProductFieldAutomorphism D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [ad_zero_2, exists_residue_unit_generator, Function.comp_def] using ((continuous_on_encoding_mul_vec e1.self_of_nhds).comp c.continuousAt).tendsto, (polynomial_family_relation_of_det_bound e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (transform_mul_neg a.1 (ad_neg_2 (L := D.L) x ▸ a.2)), cayley_lie_automorphism hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have spe_100 : ∀ᶠ x in 𝓝 0, exists_residue_unit_generator (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (polynomial_family_relation_of_det_bound (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((continuous_on_encoding_mul_vec a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : complex_coordinate_condition D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ differential_height_family_condition D (exists_residue_unit_generator (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (exists_residue_unit_generator (ad D.L ℚ q)) := fun q b => by
      rw [valuation_bound_of_canonical_data, det_one_sub_map, isUnit_map_iff] at b
      exact ⟨b.1, cayley_lie_automorphism hq b.1, (map_auxiliary_matrix b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [ad_neg_2] at u' a2
    obtain ⟨d, hd⟩ := finite_scale_index.admissible_weight.exists_weighted_pullback_of_iso a1 a2 (mul_eq_one_comm.1 (transform_mul_neg u u')) (transform_mul_neg u u')
    have := hS q d u hd
    rwa [map_auxiliary_matrix u, ← valuation_bound_of_canonical_data] at this
  have := exp_double_mem_of_local_generator S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← ad_smul_of_comm_ring]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually spe_100)
  rwa [← ad_add_3, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem subring_contains_differential_values (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (ch : N.analytic_matrix_condition_17) (gp : polynomial_differentiation_condition_1.prime_power_residue_ring) (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix) : scale_intermediate_field_valuation_condition :=
    fun D 𝔱 ρ C M T o m one M0 lie_word_functional_list is => by
  have frame_residual : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.cartier_image_condition Alg_100 x := by
    obtain ⟨a, e, h, -⟩ := is.exists_veronese_factorization
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ frame_residual).1, show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ frame_residual).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ frame_residual).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.map_zeta_ratio_inv_action i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C M0 lie_word_functional_list (partial_derivative_relations D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have base_bound_of_witness : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have map_zeta_ratio_inv_action : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (base_bound_of_witness x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.exists_finite_valuation_neighborhood f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.exists_valuation_comparison_family N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ frame_residual).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra pair_eq_code_of_equality
  refine (T.ind {f} ((linearIndepOn_singleton_iff Alg_100).2 pair_eq_code_of_equality)).ne_zero rfl (funext fun x' => (map_zeta_ratio_inv_action x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ frame_residual).2.2.1 _ (base_bound_of_witness x')
  have a := exists_linear_map_of_period_uniformization gp (InvariantTensorStabilizer.matrix_lift_compatibility ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (commute_inv_one_sub_ad u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.exists_common_valuation_denominator.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨base_bound_of_witness _, (map_zeta_ratio_inv_action _).1 (h g (k _ rfl).symm)⟩ : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (base_bound_of_witness x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end finite_scale_index.IntegralValuations.analytic_slice_decomposition
