import P.IsIntegralOfPrimeLocalTests_M14108
import P.ExistsUniformValuationBoundOfIsAlgebra_M72813
import P.SumPullbackEqOfBilinearFormEq_M47845
import P.ExistsGeometricBoundOfGenerators_M57893
import P.GradedWittAction_M80413
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G
open Matrix Filter Topology finite_scale_index.L NormedSpace
variable {n : ℕ} {L : IntegralLieBracket n} {x h v X : Fin n → ℝ} {a : ℝ}
def faithful_killing_representation (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem eq_of_slice_difference_mem : Function.Injective faithful_killing_representation := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold faithful_killing_representation at e
  linarith))
theorem IndicatorDecomposition.prime_ideal_extension_step (t : IndicatorDecomposition L x h) (wed_100 : v ∈ DifferentialHeightData L h a) (h0 : v ≠ 0) : ∃ i, a = faithful_killing_representation i := by
  unfold faithful_killing_representation
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (intertwiner_maps_neg_weight t.mem t.p wed_100) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← affine_matrix_involutive t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up wed_100 ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem IndicatorDecomposition.exists_alg_equiv_of_fixed_values (t : IndicatorDecomposition L x h) (hX : X ∈ adjoint_conjugate_bracket_coordinates L h) (e : ∀ u ∈ DifferentialHeightData L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', SurjectiveParabolicLieEndomorphism L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint t.mem.2 (ad_anticommutes_with_scaled_form t.mem t.p)
  have h0 : h ∈ adjoint_conjugate_bracket_coordinates L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.commute_or_bounded_common_multiple
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : adjoint_conjugate_bracket_coordinates L h ≤ (DifferentialHeightData L h 0 ⊓ (adjoint_conjugate_bracket_coordinates L h).comap (affine_map_intertwines L x).mulVecLin) ⊔ (DifferentialHeightData L h 1 ⊔ DifferentialHeightData L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.sum_mul_vec_eq_self z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := fixed_or_fixed_iff_ad_eigenvalue.2 (c.mul_vec_projection_eq_smul s z)
    have h3 := intertwiner_maps_neg_weight t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← affine_matrix_involutive t.mem (c.E s *ᵥ z), t.exi_138 h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ mul_vec_mem_of_weight_add hu h2, ?_⟩
      show affine_map_intertwines L x *ᵥ _ ∈ adjoint_conjugate_bracket_coordinates L h
      rw [neg_neg] at h3
      rw [(parabolic_lie_automorphism_affine t.mem.1).exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.mem_sup_of_positive_height (mul_vec_mem_of_weight_add hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ adjoint_conjugate_bracket_coordinates L h, w ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap u, ad_sub_1, sub_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := paired_representation_bounds_transport t.mem (by
    have h4 := h2 (affine_map_intertwines L x *ᵥ d) d1
    have h5 := intertwiner_maps_neg_weight t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, pairing_eq_zero_of_weights h5 hb (by norm_num),
      pairing_eq_zero_of_weights h5 ha (by norm_num), add_zero, add_zero, scaled_pairing_comm] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_mul_vec_eq_neg_swap, mulVec_smul, fixed_or_fixed_iff_ad_eigenvalue.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.exi_138 (mul_vec_mem_of_weight_add hb ha) (by norm_num), ad_mul_vec_eq_neg_swap, fixed_or_fixed_iff_ad_eigenvalue.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (map_exp_ad_eq_conj b).mul (map_exp_ad_eq_conj ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_mul_exp_neg, one_mul, exp_mul_exp_neg], ?_⟩
  rw [← mulVec_mulVec, family_count_of_projector_bound (v := h) (by rw [e1, mulVec_neg, ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_self_1]; simp), e1,
    family_count_of_projector_bound (by rw [e2, mulVec_neg, ad_mul_vec_self_1, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem parabolic_conjugation_integrality {D : IsHypersurfacePresentation} {b : D.CompactDomainData} {x h : complex_coordinate_condition D.n ℝ} (hP : AdjointSpectrumConditions b x h) (a : D.CompactDomainData)
    (ha : ∀ j, ad D.L ℝ h *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j))) : H.GradedWittAction a := by
  have hx : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : IndicatorDecomposition D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, affine_map_mul_ad hx.1, neg_mulVec], hP.exi_200, hP.differential_bound_of_chart_power⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (cartier_operator_of_perfect_field (φ ∘ h)) *ᵥ u = u ∧ ∀ z, cartier_operator_of_perfect_field (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ adjoint_conjugate_bracket_coordinates D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, fixed_or_fixed_iff_ad_eigenvalue.2 (hu.trans (one_smul _ _).symm), cartier_operator_of_perfect_field (φ ∘ z), by
          rw [real_ad_rat, ad_rat_cast_2, linear_map_comp_rat_mul_vec]⟩⟩
        rw [real_ad_rat, ← linear_map_ad_mul_vec, hu]
        exact congrArg cartier_operator_of_perfect_field (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show cartier_operator_of_perfect_field (φ ∘ _) = 0 from funext fun i => by simp [cartier_operator_of_perfect_field, ad_zero_2]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, evr_100, blm_100⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, evr_100], fun z => ?_⟩
        convert add_mem (a2 z) (blm_100 z) using 1
        funext i
        simp [cartier_operator_of_perfect_field, ad_add_3, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [ad_smul_of_comm_ring, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, residue_coordinate_1⟩ := t.exists_alg_equiv_of_fixed_values (X := cartier_operator_of_perfect_field (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.commute_or_bounded_common_multiple
    have := (h1 p ((fixed_or_fixed_iff_ad_eigenvalue.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((fixed_or_fixed_iff_ad_eigenvalue.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at residue_coordinate_1 ha
  have h_loc_561 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (hg.homogeneous_system_of_integral_extension eg hx).2 (ad_anticommutes_with_scaled_form (h := cartier_operator_of_perfect_field X) (hg.homogeneous_system_of_integral_extension eg hx) (by
    rw [residue_coordinate_1, hg.affine_map_intertwines eg, mulVec_mulVec, mul_assoc, h_loc_561, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = faithful_killing_representation i := fun s m => by
    obtain ⟨v, v0, wed_100⟩ := c.isolate_weight_component s m
    have h2 := (hg.exi_104 eg).exists_integral_commutator_expansion (cartier_operator_of_perfect_field X) v
    rw [wed_100, mulVec_smul, residue_coordinate_1, mulVec_mulVec h, h_loc_561, one_mulVec] at h2
    exact t.prime_ideal_extension_step (fixed_or_fixed_iff_ad_eigenvalue.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (faithful_killing_representation i) • c.E (faithful_killing_representation i) := fun f =>
    (c.ext f (∑ i, f (faithful_killing_representation i) • fun x : ℝ => if x = faithful_killing_representation i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [eq_of_slice_difference_mem.eq_iff]).trans (by simp only [map_sum, map_smul, AuxiliaryHypotheses.E])
  let ι : transform_compatible D.n ℚ →+* transform_compatible D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have cont_diff_at_smul_fderiv_apply : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (faithful_killing_representation i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((faithful_killing_representation i - faithful_killing_representation j)⁻¹ : ℚ) : ℝ) • (id - (faithful_killing_representation j : ℝ) • 1)) fun j _ =>
        ⟨(faithful_killing_representation i - faithful_killing_representation j)⁻¹ • (ad D.L ℚ X - faithful_killing_representation j • 1), by
          show _ = c.F _
          rw [cont_diff_at_smul_fderiv_apply, map_sub, cont_diff_at_smul_fderiv_apply, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_rat_cast_2]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (faithful_killing_representation i : ℝ) - faithful_killing_representation j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (eq_of_slice_difference_mem.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (eq_of_slice_difference_mem.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.spectral_projection_fixes_eigenvector (a := faithful_killing_representation 4) ((ha j).trans (by rw [show faithful_killing_representation 4 = 1 by norm_num [faithful_killing_representation], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from lifted_matrix_mul_vec _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, AuxiliaryHypotheses.E, AuxiliaryHypotheses.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, eq_of_slice_difference_mem.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_locus D ((-2 * Real.log s) • cartier_operator_of_perfect_field X)
  rw [ad_smul_of_comm_ring, show (-2 * Real.log s) • ad D.L ℝ (cartier_operator_of_perfect_field X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cont_diff_at_smul_fderiv_apply, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [faithful_killing_representation, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (cartier_operator_of_perfect_field z)
    rw [show ι α *ᵥ _ = _ from lifted_matrix_mul_vec _ _, ad_rat_cast_2, ad_rat_cast_2] at this
    rw [map_mul, map_mul]
    exact this

theorem finite_matrix_condition_of_reduction (red : valuation_reduction_principle) (sq : period_uniformization_near_ultrafilter_limit) : H.finite_matrix_condition_43 := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.exists_ultraproduct_field_maps {y | ∃ P ∈ (PP : Set (matrix_transformation_group D.n)), D.CompatibleValuationFamily P c y} {a | H.GradedWittAction a} IsHypersurfacePresentation.CompactDomainData.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩ (hP.mono fun y h => ⟨⟨h.1, mem_derivation_residue_set_top⟩, h⟩)
    exact ⟨a, parabolic_conjugation_integrality p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end finite_scale_index.analytic_on_complex_ball.G
