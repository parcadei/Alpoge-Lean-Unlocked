import P.SubmoduleLimitModel_M50531
import P.LocalComponentLifting_M26917
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671
import P.ExistsInvolutiveOrthogonalComplement_M09712
import P.NotCountableImageBall_M88619
import P.IsClosedBoundedCentralizer_M50359

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L Asymptotics
open NormedSpace (exp)
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over)
section
variable {𝔸 ι : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸)) {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → 𝔸} {X Y : 𝔸}
include cl
theorem algebraic_dependence_over_tower (m : ∀ᶠ i in l, exp (x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) : exp X ∈ C := by
  have t := (tendsto_nat_floor_div_atTop.comp hr).smul h
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [m, hr.eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  exact pow_mem a _
theorem exp_smul_mem_of_tendsto (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) (t : ℝ) :
    exp (t • X) ∈ C := by
  rcases lt_trichotomy t 0 with n | rfl | p
  · exact algebraic_dependence_over_tower cl (.of_forall fun i => (m i).2) (hr.const_mul_atTop (neg_pos.2 n)) (by simpa [mul_smul] using h.const_smul t)
  · simpa using one_mem C
  · exact algebraic_dependence_over_tower cl (.of_forall fun i => (m i).1) (hr.const_mul_atTop p) (by simpa [mul_smul] using h.const_smul t)
theorem exp_add_mem (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have d : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X + Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  have e : exp ((0 : ℝ) • X) * exp ((0 : ℝ) • Y) = exp 0 := by simp
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  exact algebraic_dependence_over_tower cl (((e ▸ d.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually h.eventually_right_inverse |>.mono fun t a =>
    a.symm ▸ mul_mem (hX t) (hY t)) tendsto_inv_nhdsGT_zero k
end
section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {C : Submonoid (transform_compatible n ℝ)} (cl : IsClosed (C : Set (transform_compatible n ℝ))) {X Y : transform_compatible n ℝ}
include cl
theorem exp_mem_of_scaled_limit {r : ℕ → ℝ} {x : ℕ → transform_compatible n ℝ} (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r atTop atTop)
    (h : Tendsto (fun i => r i • x i) atTop (𝓝 X)) (t : ℝ) : exp (t • X) ∈ C := exp_smul_mem_of_tendsto cl m hr h t
theorem exp_add_mem_of_real_lines (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := exp_add_mem cl hX hY
end

theorem is_term_rec {D : IsHypersurfacePresentation} {g g' : transform_compatible D.n ℝ} (a : SurjectiveParabolicLieEndomorphism D.L g) (i : g * g' = 1) {x} (hx : x ∈ D.X) (f : g *ᵥ x = x) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => g ^ (N k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, -, hK⟩ := lie_matrix_subgroup.Int_100.exists_uniform_residue_bound D
  have b : ∀ {g g' : transform_compatible D.n ℝ}, SurjectiveParabolicLieEndomorphism D.L g → g * g' = 1 → g *ᵥ x = x → ∀ k : ℕ, g ^ k ∈ Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (K * ((1 + ‖x‖) * (1 + ‖x‖))) := fun {g g'} a i f k p _ q _ => by
    have : g ^ k *ᵥ x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, f, ih]
    exact abs_le.1 ((hK _ ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one k i), E.comm_ring_condition.parabolic_lie_automorphism_pow a k⟩ x hx p q).trans_eq (by rw [this]))
  have c := isCompact_univ_pi fun _ : Fin D.n => isCompact_univ_pi fun _ : Fin D.n =>
    isCompact_Icc (a := -(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (b := K * ((1 + ‖x‖) * (1 + ‖x‖)))
  have i' := mul_eq_one_comm.1 i
  obtain ⟨⟨A, A'⟩, -, φ, local_congruence_of_intertwining, t⟩ := IsCompact.tendsto_subseq (X := Mie_100 D.n × Mie_100 D.n) (c.prod c)
    (x := fun k => (of.symm (g ^ k), of.symm (g' ^ k))) fun k =>
    ⟨b a i f k, b (a.exi_104 i) i' (by nth_rewrite 1 [← f]; rw [mulVec_mulVec, i', one_mulVec]) k⟩
  have t1 : Tendsto (fun k => g ^ φ k) atTop (𝓝 (of A)) := t.fst_nhds
  have t2 : Tendsto (fun k => g' ^ φ k) atTop (𝓝 (of A')) := t.snd_nhds
  choose N hN using fun k => Nat.exists_eq_add_of_lt (local_congruence_of_intertwining (Nat.lt_succ_self k))
  refine ⟨N, tendsto_nhds_unique ((t1.mul t2).congr fun k => pow_mul_pow_eq_one _ i) tendsto_const_nhds ▸
    ((t1.comp (tendsto_add_atTop_nat 1)).mul t2).congr fun k => ?_⟩
  rw [Function.comp, show φ (k + 1) = N k + 1 + φ k by have := hN k; simp only [Nat.succ_eq_add_one] at this; omega, pow_add _ _ (φ k),
    mul_assoc, pow_mul_pow_eq_one _ i, mul_one]

theorem centralizer_subset_of_adjoint_exponentials (gp : prime_power_residue_ring) {D : IsHypersurfacePresentation} {C : Submonoid (transform_compatible D.n ℝ)} (cl : IsClosed (C : Set (transform_compatible D.n ℝ))) (top : ∀ v, exp (ad D.L ℝ v) ∈ C) :
    BoundedCentralizerWitness D ⊆ C := by
  obtain ⟨-, -, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -⟩ := gp D
  have nb : ∀ᶠ g in 𝓝[{g | N.ProductFieldAutomorphism D g}] 1, g ∈ C := mem_of_superset (level_subgroup_of_matrix_and_polynomial _ univ_mem) (by
    rintro _ ⟨v, -, rfl⟩
    exact top v)
  refine fun g m => isPreconnected_connectedComponentIn.induction₂' (fun a b => a ∈ C → b ∈ C) (fun a map_tensor_action_1 => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) (one_mem_bounded_centralizer_1 D) m (one_mem C)
  by_cases h : a ∈ C
  · have : Tendsto (a⁻¹ * ·) (𝓝[BoundedCentralizerWitness D] a) (𝓝[{g | N.ProductFieldAutomorphism D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨nonsing_inv_mul a (lift_compatibility_of_intertwining a map_tensor_action_1).1.1.1 ▸ ((continuous_const_mul _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun b combine_algebra_blocks => (lift_compatibility_of_intertwining _ ((lift_compatibility_of_intertwining _ (lift_compatibility_of_intertwining a map_tensor_action_1).2.1).2.2 b combine_algebra_blocks)).1.1⟩
    exact (this.eventually nb).mono fun b k => ⟨fun _ => mul_nonsing_inv_cancel_left a b (lift_compatibility_of_intertwining a map_tensor_action_1).1.1.1 ▸ mul_mem h k, fun _ => h⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (cl.isOpen_compl.mem_nhds h) fun b k => ⟨fun p => (h p).elim, fun p => (k p).elim⟩)
theorem fixed_vector_infinite_order_condition (gp : prime_power_residue_ring) (conjugate_matrix_action_bound : growth_subalgebra.valued_polynomial_condition_4) {D : IsHypersurfacePresentation} {M : ℕ} {τ : transform_compatible D.n ℚ} (sp : W.valuative_differential_condition D) (M0 : 0 < M) (iso : D.OrderedFamilyIso D τ) {x} (hx : x ∈ D.X)
    (fx : bifiltration_and_deriv_compatibility_of_over τ *ᵥ x = x) (exists_extension_matrix_data : ¬ IsOfFinOrder τ) {C : Submonoid (transform_compatible D.n ℝ)} (cl : IsClosed (C : Set (transform_compatible D.n ℝ))) (m1 : bifiltration_and_deriv_compatibility_of_over τ ∈ C)
    (dot_product_singleton_words : ∀ γ ∈ D.norm_kronecker_eq_mul M, exists_congruent_lift_of_small_coordinates ℝ γ ∈ C) : BoundedCentralizerWitness D ⊆ C := by
  obtain ⟨-, -, -, level_subgroup_of_matrix_and_polynomial, -⟩ := gp D
  obtain ⟨c, hc⟩ : ∃ c : Submodule ℝ (complex_coordinate_condition D.n ℝ), ∀ v, v ∈ c ↔ ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C :=
    ⟨⟨⟨⟨{v | ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C}, fun a b t => by
      rw [ad_add_3, smul_add]; exact exp_add_mem_of_real_lines cl (fun s => by rw [smul_smul]; exact a _) fun s => by rw [smul_smul]; exact b _⟩,
      fun t => by simpa [ad_zero_2] using one_mem C⟩, fun s v a t => by rw [ad_smul_of_comm_ring, smul_smul]; exact a _⟩, fun _ => Iff.rfl⟩
  have id := conjugate_matrix_action_bound D M ℝ M0 (finitary_prime_condition.MatrixAction.not_countable_image_ball sp) c fun γ m v a => (hc _).2 fun t => by
    have := mul_mem (mul_mem (dot_product_singleton_words γ m) ((hc v).1 a t)) (dot_product_singleton_words _ (inv_mem m))
    rwa [← inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ).1), inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1,
      mul_smul_comm, smul_mul_assoc, ← congruent_lift_transformation (((canonical_heights D M).1 γ).1 m).1] at this
  suffices top : c = ⊤ from centralizer_subset_of_adjoint_exponentials gp cl fun v => by simpa using (hc v).1 (top.ge trivial) 1
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := ℝ) D.mem
  have mul_vec_mem_ideal_1 : ∀ v, ∀ b ∈ o c, ad D.L ℝ v *ᵥ b ∈ o c := fun v b m => (def_101 _ _).2 fun w a =>
    neg_eq_zero.1 ((ad_skew_adjoint v w b).symm.trans ((def_101 _ _).1 m _ (id v w a)))
  have analytic_comparison_of_trace : ∀ b ∈ c, b ∈ o c → b = 0 := fun b m m' => by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, (def_101 _ _).1 (by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem m' (Submodule.smul_mem _ _ (mul_vec_mem_ideal_1 _ _ (mul_vec_mem_ideal_1 _ _ m')))) b m, neg_zero])
  have cm : ∀ u ∈ c, ∀ b ∈ o c, Commute (ad D.L ℝ u) (ad D.L ℝ b) := fun u m b m' => sub_eq_zero.1 (by
    rw [← ad_mul_vec_eq_commutator, analytic_comparison_of_trace _ (by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (id b u m)) (mul_vec_mem_ideal_1 u b m'), ad_zero_2])
  have projective_line_zero_count : ∀ V, (∀ b ∈ o V, b = 0) → V = ⊤ := fun V h => eq_top_iff.2 fun v _ => ist_100 V ▸ (def_101 _ _).2 fun b m => by rw [h b m, zero_dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ, ∀ v, P v ∈ o c ∧ v - P v ∈ c := by
    have := projective_line_zero_count (o c ⊔ c) fun b m => analytic_comparison_of_trace b (ist_100 c ▸ (def_101 _ _).2 fun w a => (def_101 _ _).1 m w (Submodule.mem_sup_left a))
      ((def_101 _ _).2 fun w a => (def_101 _ _).1 m w (Submodule.mem_sup_right a))
    obtain ⟨R, e⟩ := ((o c).subtype.coprod c.subtype).exists_rightInverse_of_surjective (by
      rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])
    exact ⟨(o c).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ R, fun v => ⟨(R v).1.2,
      Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun e v).symm) (R v).2.2⟩⟩
  have a : SurjectiveParabolicLieEndomorphism D.L (bifiltration_and_deriv_compatibility_of_over τ) := hom_intertwines_ad iso.2.2
  have i := mul_nonsing_inv (bifiltration_and_deriv_compatibility_of_over τ) ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijective_mul_vec_and_image_cover iso).1.1))
  obtain ⟨N', h_arg_14657⟩ := is_term_rec a i hx fx
  have ad_cube_apply_eq_ad_apply : (bifiltration_and_deriv_compatibility_of_over τ)⁻¹ ∈ C := cl.mem_of_tendsto (one_mul (bifiltration_and_deriv_compatibility_of_over τ)⁻¹ ▸ h_arg_14657.mul_const _) (.of_forall fun k => by
    rw [pow_succ, mul_assoc, i, mul_one]; exact pow_mem m1 _)
  have ap : ∀ k : ℕ, ∃ j : ℕ, ∃ v ∈ Metric.ball (0 : complex_coordinate_condition D.n ℝ) (1 / (k + 1)), exp (ad D.L ℝ v) = bifiltration_and_deriv_compatibility_of_over τ ^ (j + 1) := fun k =>
    (((tendsto_nhdsWithin_iff (s := {g | N.ProductFieldAutomorphism D g})).2 ⟨h_arg_14657, .of_forall fun k => ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one _ i), E.comm_ring_condition.parabolic_lie_automorphism_pow a _⟩⟩).eventually
      (level_subgroup_of_matrix_and_polynomial _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists.elim fun j h => ⟨_, h⟩
  choose j v v1 v2 using ap
  obtain ⟨k, z⟩ : ∃ k, P (v k) = 0 := by
    by_contra! n
    have exists_ring_maps_with_nilpotent_images : Tendsto (fun k => ‖P (v k)‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((P.continuous_of_finiteDimensional.tendsto 0).comp (squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (v1 k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).norm, .of_forall fun k => norm_pos_iff.2 (n k)⟩
    obtain ⟨w, tez_100, φ, local_congruence_of_intertwining, t⟩ := (isCompact_sphere (0 : complex_coordinate_condition D.n ℝ) 1).tendsto_subseq (x := fun k => ‖P (v k)‖⁻¹ • P (v k)) fun k =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (n k))
    refine Metric.ne_of_mem_sphere tez_100 one_ne_zero (analytic_comparison_of_trace w ((hc w).2 (exp_mem_of_scaled_limit cl (x := fun k => ad D.L ℝ (P (v (φ k)))) (fun k => ?_)
      (tendsto_inv_nhdsGT_zero.comp (exists_ring_maps_with_nilpotent_images.comp local_congruence_of_intertwining.tendsto_atTop)) ((((matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.tendsto w).comp t).congr
        fun k => ad_smul_of_comm_ring _ _))) ((o c).closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => (o c).smul_mem _ (hP _).1)))
    have u := (hc _).1 (hP (v (φ k))).2
    have q : Commute (ad D.L ℝ (v (φ k) - P (v (φ k)))) (ad D.L ℝ (v (φ k))) := by
      simpa [← ad_add_3] using (Commute.refl _).add_right (cm _ (hP (v (φ k))).2 _ (hP (v (φ k))).1)
    have p1 := mul_mem (u (-1)) (pow_mem m1 (j (φ k) + 1))
    have p2 := mul_mem (u 1) (pow_mem ad_cube_apply_eq_ad_apply (j (φ k) + 1))
    rw [← v2, neg_one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_left, ad_sub_1, neg_sub, sub_add_cancel] at p1
    rw [inv_pow', ← v2, ← Matrix.exp_neg, one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_right, ad_sub_1, ← sub_eq_add_neg,
      sub_sub_cancel_left] at p2
    exact ⟨p1, p2⟩
  have definable_of_prime_presentations : ∀ b ∈ o c, exists_positive_trace_ratio (τ ^ (j k + 1)) *ᵥ b = b := fun b m => ad_injective_1 D.mem (by
    rw [show exists_positive_trace_ratio (τ ^ (j k + 1)) = exp (ad D.L ℝ (v k)) from (map_pow (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℝ) τ _).trans (v2 k).symm, (map_exp_ad_eq_conj _).adjoint_matrix_eq (exp_mul_exp_neg _),
      (cm _ (by simpa [z] using (hP (v k)).2) b m).exp_left.eq, mul_assoc, exp_mul_exp_neg, mul_one])
  obtain h | h := sp.2 (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}) fun y w m => by
    refine (Submodule.span_le (p := Submodule.comap (ad D.L ℚ y).mulVecLin
      (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}))).2 ?_ m
    rintro _ ⟨b, m, φ, rfl⟩
    exact Submodule.subset_span ⟨_, mul_vec_mem_ideal_1 (cartier_operator_of_perfect_field y) b m, φ, by rw [ad_rat_cast_2, linear_map_comp_rat_mul_vec]; rfl⟩
  · exact projective_line_zero_count c fun b m => (mul_vec_mem_of_generators (U := ⊥) (W := ⊥)).2 (fun y e => by rw [show y = 0 from e]; exact _root_.funext fun _ => Rat.cast_zero)
      (mem_real_span_of_rational_duals.2 fun φ => h.le (Submodule.subset_span ⟨b, m, φ, rfl⟩))
  refine (exists_extension_matrix_data (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (j k).succ_pos, mulVec_injective (_root_.funext fun y => ?_)⟩)).elim
  refine (Submodule.span_le (p := LinearMap.eqLocus (τ ^ (j k + 1)).mulVecLin (1 : transform_compatible D.n ℚ).mulVecLin)).2 ?_ (h.ge (x := y) trivial)
  rintro _ ⟨b, m, φ, rfl⟩
  exact (linear_map_comp_rat_mul_vec φ _ b).symm.trans (by rw [definable_of_prime_presentations b m]; exact (one_mulVec _).symm)
theorem matrix_condition_of_eq_one : continuous_measure_condition_8 := by
  intro gp conjugate_matrix_action_bound D M τ sp M0 iso ⟨_, hx, fx⟩ exists_extension_matrix_data
  have m := Submonoid.subset_closure (s := insert τ (pairing_condition_of_abs_det_le '' D.norm_kronecker_eq_mul M))
  generalize Submonoid.closure (insert τ (pairing_condition_of_abs_det_le '' D.norm_kronecker_eq_mul M)) = S at m ⊢
  have e : ((S.map (E.comm_ring_condition.intermediate_field_of_polynomial_hypotheses ℝ)).topologicalClosure : Set (transform_compatible D.n ℝ)) = closure (bifiltration_and_deriv_compatibility_of_over '' S) := congrArg closure (Submonoid.coe_map _ _)
  rw [← e]
  exact fixed_vector_infinite_order_condition gp conjugate_matrix_action_bound sp M0 iso hx fx exists_extension_matrix_data (Submonoid.isClosed_topologicalClosure _) (e.ge (subset_closure ⟨_, m (Set.mem_insert _ _), rfl⟩))
    fun γ g => e.ge (subset_closure ⟨_, m (Set.mem_insert_of_mem _ ⟨γ, g, rfl⟩), E.ContinuousPrimeFamilies.map_integral_transform γ⟩)

end finite_scale_index.polynomial_differentiation_condition_1.M
