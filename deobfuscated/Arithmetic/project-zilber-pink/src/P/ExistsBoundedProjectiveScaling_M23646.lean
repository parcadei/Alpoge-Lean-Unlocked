import P.ExistsRingMapsWithNilpotentImages_M87536
import P.FieldRangeLeOfRatiosGenerate_M20186
import P.MemOfCoordinateExtension_M83225

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PrimeToLevelData
open Matrix Filter Topology Metric
open finite_scale_index.N.AnalyticDerivatives (principal_map_idempotent mem_of_coordinate_extension)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) {y : complex_coordinate_condition D.n ℝ} {f : differential_generation_condition D} {k : ℕ}

abbrev adjoint_lie_word_functional (y : complex_coordinate_condition D.n ℝ) (k : ℕ) := Mie_100 (fun x z : ℂ × complex_coordinate_condition D.n ℂ => (0, ad D.L ℂ x.2 *ᵥ z.2))
  {x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.exi_101 y * ad D.L ℂ x.2).trace} (1, 0) k
abbrev exists_bounded_projective_scaling (l : Fin D.n) : ℂ × complex_coordinate_condition D.n ℂ := (0, Pi.single l 1)
abbrev loc_100 (i : Fin K.N) : ℂ × complex_coordinate_condition D.n ℂ := (0, K.B *ᵥ Pi.single i 1)
theorem coordinate_functional_chart_formula (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (h : analytic_at_point D f y) :
    adjoint_lie_word_functional y k fun w => tendsto_diagonal_of_uniform K.V w (K.hat k f) (s, K.cd y) := by
  obtain ⟨ana_103, li, cm, -, r⟩ := complex_differentiable_iff_antilinear_zero D K
  obtain ⟨i, e⟩ := (r y hy).2 s
  have v := fun x => ana_103 x (s, K.cd y)
  have a := analytic_at_iterated_directional_derivative v (((e k f).1 s0).1 h)
  have c : ∀ x w F, tendsto_diagonal_of_uniform K.V (x :: w) F = exists_monic_division_degree_bound K.V x (tendsto_diagonal_of_uniform K.V w F) := fun _ _ _ => rfl
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩
  · simp only [iterated_deriv_append_1]
    refine Eq.trans (congrArg (tendsto_diagonal_of_uniform K.V u · _) (funext fun q => ?_)) (eventually_transform_add v (a (x :: w)) (a (z :: w)) u).eq_of_nhds
    rw [c, exists_monic_division_degree_bound, (li q).1.map_add, map_add]; rfl
  · simp only [iterated_deriv_append_1]
    refine Eq.trans (congrArg (tendsto_diagonal_of_uniform K.V u · _) (funext fun q => ?_)) (congrFun (iterated_deriv_smul_eventually t u) _)
    rw [c, exists_monic_division_degree_bound, (li q).1.map_smul, map_smul]; rfl
  · simp only [iterated_deriv_append_1]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq ((eventually_transform_add v (a _) (a _) u).symm.trans (diagonal_limit_congr
      ((a w).eventually_analyticAt.mono fun q b => add_eq_of_eq_add_neg (sub_eq_iff_eq_add'.1 (cm x z q _ b))) u)).eq_of_nhds)
  · beta_reduce
    rw [c, exists_monic_division_degree_bound, show x = (x.1, 0) + (0, x.2) by simp, (li _).1.map_add, i _ m.1, ← (li _).1.map_add, m.2, Prod.mk_add_mk,
      add_neg_cancel, add_zero, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
  · rw [iterated_deriv_append_1]
    refine (diagonal_limit_congr ((e k f).2 h _) w).eq_of_nhds.trans
      (Eq.trans (congrArg (tendsto_diagonal_of_uniform K.V w · _) (funext fun q => ?_)) (congrFun (iterated_deriv_smul_eventually (k : ℂ) w) _))
    simp only [ScaledLaurentMonomialData.hat, ScaledLaurentMonomialData.scaled_product_le, exists_monic_division_degree_bound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
    ring
theorem map_mul_vec_comp_eq_comp_mul_vec (σ : ℂ ≃+* ℂ) (G : transform_compatible D.n ℂ) (v : complex_coordinate_condition D.n ℂ) : G.map σ *ᵥ (σ ∘ v) = σ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec (σ : ℂ →+* ℂ) G v j).symm
include K in
theorem adjoint_transport_symm (jacobian_matrix_identity : analytic_continuity_condition_9) (d : RationalAndLocalMatrixData D) {ν} (h : adjoint_lie_word_functional d.y' k ν) : adjoint_lie_word_functional d.y k fun w => d.σ.symm (ν (w.map d.τ)) := by
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  · rw [show d.τ (x + z) = d.τ x + d.τ z from Prod.ext (map_add d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_add d.σ _ _)).trans (mulVec_add d.h (d.σ ∘ x.2) (d.σ ∘ z.2))), (h.lin _ _).map_add, map_add]
  · rw [show d.τ (t • x) = d.σ t • d.τ x from Prod.ext (map_mul d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_mul d.σ _ _)).trans (mulVec_smul d.h (d.σ t) (d.σ ∘ x.2))), (h.lin _ _).map_smul, smul_eq_mul, map_mul, d.σ.symm_apply_apply, smul_eq_mul]
  · rw [← map_sub, h.ope_100, map_neg]
    simp only [RationalAndLocalMatrixData.τ, map_zero]
    rw [mulVec_mulVec, ← d.ok.2.2.1.2, ← mulVec_mulVec, ← map_mul_vec_comp_eq_comp_mul_vec, show ad D.L ℂ (d.σ ∘ x.2) = (ad D.L ℂ x.2).map d.σ by
      ext i j; simp [ad, Matrix.sum_apply]]
  · obtain ⟨a, b⟩ := (jacobian_matrix_identity D K d).2.2.1 x.2
    rw [h.iso (d.τ x) ⟨a.1 m.1, (congrArg _ m.2).trans (b m.1)⟩, map_zero]
  · rw [show d.τ (1, 0) = (1, 0) from Prod.ext (map_one d.σ)
      ((congrArg d.h.mulVec (funext fun _ => map_zero d.σ)).trans (mulVec_zero _)), List.map_nil, h.map_partial_sum, map_mul, map_natCast]
theorem sum_smul_local_eval (v : Fin K.N → ℂ) : ∑ i, v i • loc_100 K i = (0, K.B *ᵥ v) := by
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, mulVec_smul, and_self]
theorem frobenius_semilinear_generation (ch : N.analytic_matrix_condition_17) (hy : y ∈ D.X) (x : ℂ × complex_coordinate_condition D.n ℂ) : x ∈ Submodule.span ℂ (insert (1, 0)
    ({x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.exi_101 y * ad D.L ℂ x.2).trace} ∪ Set.range (loc_100 K))) := by
  have d := (((ch D).1 _ exists_bounded_polynomial_coefficients).2 y hy).2.2.1
  have q : D.pm y * D.pm y = D.pm y := principal_map_idempotent (mem_of_coordinate_extension hy)
  obtain ⟨η, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) x.2
  obtain ⟨z, hz⟩ : ∃ z, z = x.2 - K.B *ᵥ K.A *ᵥ η := ⟨_, rfl⟩
  rw [show x = (x.1 - (D.exi_101 y * ad D.L ℂ z).trace) • (1, 0) + (((D.exi_101 y * ad D.L ℂ z).trace, z) + ∑ i, (K.A *ᵥ η) i • loc_100 K i) by
    rw [sum_smul_local_eval]; simp [hz]]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (add_mem (Submodule.subset_span
    (.inr (.inl ⟨?_, rfl⟩))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inr ⟨i, rfl⟩)))))
  rw [hz, ← e, mulVec_mulVec, K.norm_bound_operator_action.2, ← sub_mulVec, mulVec_mulVec, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (D.pm y), q,
    mul_one, sub_self, zero_mul, add_zero, sub_self, zero_mulVec]
variable (k f y) in
def exists_bounded_coeffs_of_mem_span (h : transform_compatible D.n ℂ) (σ : ℂ ≃+* ℂ) (w : List (Fin K.N)) : ℂ :=
  exists_ring_maps_with_nilpotent_images (fun l i => (h⁻¹ * K.B) l i) w fun u => σ (tendsto_diagonal_of_uniform K.V (u.map exists_bounded_projective_scaling) (K.hat k f) (1, K.cd y))
theorem slice (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) {F : ℂ × (Fin K.N → ℂ) → ℂ} {s v} (a : AnalyticAt ℂ F (s, v)) (w : List (Fin K.N)) :
    tendsto_diagonal_of_uniform eval_two_relation_of_algebraic_coefficients w (fun v => F (s, v)) v = tendsto_diagonal_of_uniform K.V (w.map (loc_100 K)) F (s, v) := (pull (W := eval_two_relation_of_algebraic_coefficients) (β := loc_100 K)
  (fun x => (complex_differentiable_iff_antilinear_zero D K).1 x _) rfl _ (hasFDerivAt_prodMk_right s) (fun _ _ => (((complex_differentiable_iff_antilinear_zero D K).2.1 _).2 _).symm) a w).eq_of_nhds
theorem local_evaluation_eq_of_invertible {h : transform_compatible D.n ℂ} (u : IsUnit h.det) (i : Fin K.N) :
    loc_100 K i = ∑ l, (h⁻¹ * K.B) l i • ((0, h *ᵥ Pi.single l 1) : ℂ × complex_coordinate_condition D.n ℂ) := by
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
  have := congrFun (congrFun (mul_nonsing_inv_cancel_left h K.B u) j) i
  simpa [Prod.snd_sum, mul_apply (M := h), mul_comm] using this.symm
theorem addition_formula_derivatives (ch : N.analytic_matrix_condition_17) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (c : RationalAndLocalMatrixData D) (h : analytic_at_point D f c.y) :
    (∀ l l', l.Perm l' → exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ l = exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ l') ∧ ∀ f', analytic_at_point D f' c.y' →
      (∀ w, tendsto_diagonal_of_uniform K.V (w.map (loc_100 K)) (K.hat k f') (c.s, K.cd c.y') = exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ w) → K.J c k f f' := by
  obtain ⟨d, d1, d2, d3, analytic_complexity_bound, -⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  have i : ∀ w : List (ℂ × complex_coordinate_condition D.n ℂ), (w.map c.τ).map d.τ = w := fun w => List.map_map.trans (List.map_id'' (fun x => by
    simp only [Function.comp_apply, RationalAndLocalMatrixData.τ, d1, analytic_complexity_bound]
    rw [map_mul_vec_comp_eq_comp_mul_vec, mulVec_mulVec, nonsing_inv_mul _ c.ok.2.2.1.1, one_mulVec]
    exact Prod.ext (c.σ.symm_apply_apply _) (funext fun _ => c.σ.symm_apply_apply _)) w)
  have F := adjoint_transport_symm K jacobian_matrix_identity d (d3 ▸ coordinate_functional_chart_formula (k := k) K complex_differentiable_iff_antilinear_zero c.ok.1 one_ne_zero h :)
  rw [d1, d2, d3, RingEquiv.symm_symm] at F
  have e := fun w => (multilinear_map_list_sum (a := c.τ ∘ exists_bounded_projective_scaling) (fun i => (local_evaluation_eq_of_invertible K c.ok.2.2.1.1 i).trans (Finset.sum_congr rfl fun l _ => by
    simp only [Function.comp_apply, RationalAndLocalMatrixData.τ, map_zero]
    congr 3; ext j; simp [Pi.single_apply, apply_ite c.σ])) w F.lin).trans
      (show _ = exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ w by simp only [← List.map_map, i]; rfl)
  have b : ∀ v, D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := fun v => by rw [mulVec_mulVec, K.op.2.2.2.2]
  have o := fun y m s f n => (((((complex_differentiable_iff_antilinear_zero D K).2.2.2.2 y m).2 s).2 k f).1 n).1
  refine ⟨fun l l' p => (e l).symm.trans ((F.sym (fun i j => Prod.ext rfl ?_) p).trans (e l')), fun f' h' z =>
    ⟨o _ c.ok.1 _ _ one_ne_zero h, o _ c.ok.2.1 _ _ c.ok.2.2.2.1 h', fun w => ?_⟩⟩
  · exact ((congrArg _ (b _).symm).trans (mulVec_mulVec _ _ _)).trans
      ((congrArg (· *ᵥ _) (N.AnalyticDerivatives.ad_mul_projection_eq_zero (mem_of_coordinate_extension exists_bounded_polynomial_coefficients) (b _))).trans (zero_mulVec _))
  · have := F.ext (coordinate_functional_chart_formula K complex_differentiable_iff_antilinear_zero c.ok.2.1 c.ok.2.2.2.1 h') (frobenius_semilinear_generation K ch c.ok.2.1) (fun w => (e w).trans (z w).symm) (w.map c.τ)
    rwa [i] at this
theorem analytic_at_comp_coord (hy : y ∈ D.X) {S : (Fin K.N → ℂ) → ℂ} (a : AnalyticAt ℂ S (K.cd y)) : analytic_at_point D (fun x => S (K.cd x)) y :=
  have e : ∀ x ∈ D.X, K.A *ᵥ D.co D.y₀ x = K.cd x := fun x m => by
    rw [← (K.bij.2 x m).2.2, mulVec_mulVec, K.norm_bound_operator_action.1, one_mulVec]
  ⟨_, a.comp_of_eq ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _) (e y hy),
    eventually_mem_nhdsWithin.mono fun x m => congrArg S (e x m).symm⟩
theorem bounded_coefficient_congr (ch : N.analytic_matrix_condition_17) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (c : RationalAndLocalMatrixData D) (h : analytic_at_point D f c.y) {S : (Fin K.N → ℂ) → ℂ}
    (a : AnalyticAt ℂ S (K.cd c.y')) (z : (∀ l l', l.Perm l' → exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ l = exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ l') →
      ∀ w, tendsto_diagonal_of_uniform eval_two_relation_of_algebraic_coefficients w S (K.cd c.y') = exists_bounded_coeffs_of_mem_span K c.y f k c.h c.σ w) : K.J c k f fun x => (c.s ^ k)⁻¹ * S (K.cd x) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := addition_formula_derivatives (k := k) K ch complex_differentiable_iff_antilinear_zero jacobian_matrix_identity c h
  have h' := analytic_at_comp_coord K c.ok.2.1 (S := fun v => (c.s ^ k)⁻¹ * S v) (analyticAt_const.mul a)
  refine mul_106 _ h' fun w => ?_
  rw [← slice K complex_differentiable_iff_antilinear_zero ((((((complex_differentiable_iff_antilinear_zero D K).2.2.2.2 _ c.ok.2.1).2 _).2 k _).1 c.ok.2.2.2.1).1 h'), ← z shifted_commutator_sandwich_eq_zero]
  refine (diagonal_limit_congr (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ c.ok.2.1).1) fun v m => ?_) w).eq_of_nhds
  change c.s ^ k * (_ * S (K.cd (K.pt v))) = S v
  rw [(K.bij.1 v m).2, mul_inv_cancel_left₀ (pow_ne_zero _ c.ok.2.2.2.1)]

theorem admissible_growth_of_jacobian (ch : N.analytic_matrix_condition_17) (exists_uniform_theta_exponent : valuation_tuple_number_field_condition) (complex_differentiable_iff_antilinear_zero : arithmetic_dedekind_domain_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) : admissible_growth := by
  intro D K k f y hy pf
  classical
  have h : analytic_at_point D f y := (((((complex_differentiable_iff_antilinear_zero D K).2.2.2.2 y hy).2 1).2 k f).1 one_ne_zero).2
    (let ⟨_, _, i, e, a⟩ := pf; (a i).1.congr e.symm)
  obtain ⟨b, evr_100, blm_100⟩ := exists_uniform_theta_exponent _ _ K.V (complex_differentiable_iff_antilinear_zero D K).1 _ _ pf (Finset.univ.image exists_bounded_projective_scaling)
  have m : ∀ u : List (Fin D.n), ∀ x ∈ u.map exists_bounded_projective_scaling, x ∈ Finset.univ.image exists_bounded_projective_scaling := fun u =>
    List.forall_mem_map.2 fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ g σ, ∑ i, ∑ l, ‖(g⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖σ z‖ ≤ R → has_normalized_inverse_data C (exists_bounded_coeffs_of_mem_span K y f k g σ) := fun R => by
    obtain ⟨C, hC⟩ := blm_100 R
    refine ⟨(|R| + 1) * |C|, by positivity, fun g σ r w => ?_⟩
    have r1 := fun i => Finset.single_le_sum (f := fun i => ∑ l, ‖(g⁻¹ * K.B) l i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    have r2 : 0 ≤ ∑ z ∈ b, ‖σ z‖ := by positivity
    refine (norm_word_sum_le (M := |R| + 1) (R := |C| ^ (w.length + 1) * w.length.factorial) (fun i => by linarith [r1 i, le_abs_self R])
      (by positivity) (by positivity) w fun u e => (hC σ (fun z n => ((Finset.single_le_sum (f := fun z => ‖σ z‖)
        (fun _ _ => norm_nonneg _) n).trans (le_add_of_nonneg_left (by positivity))).trans r) _ (m u)).trans ?_).trans ?_
    · rw [List.length_map, e, ← abs_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) (by positivity)
  have fx : ∀ c : RationalAndLocalMatrixData D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f := fun c e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff z => by
    refine (addition_formula_derivatives K ch complex_differentiable_iff_antilinear_zero jacobian_matrix_identity c (e1 ▸ h)).2 f (e2 ▸ h) fun w => ?_
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
    refine (multilinear_map_list_sum (local_evaluation_eq_of_invertible K (h := 1) (by simp)) w (coordinate_functional_chart_formula K complex_differentiable_iff_antilinear_zero hy one_ne_zero h).lin).trans (congrArg _ (funext fun u => ?_))
    simp only [one_mulVec]
    exact (RingHom.eqOn_set_closure (f := (c.σ : ℂ →+* ℂ)) (g := .id ℂ) z (evr_100 _ (m u))).symm
  refine ⟨?_, ⟨b, fx⟩, fun c e t => ?_⟩
  · rintro c rfl
    obtain ⟨C, C0, hC⟩ := norm_sq_mul_pow_le_sum_of_squares _
    obtain ⟨r, tendsto_inv_pow_at_top_zero, S, s1, -⟩ := exists_local_coefficient_section C0 (K.cd c.y')
    obtain ⟨a, j⟩ := s1 _ (hC c.h c.σ le_rfl)
    exact ⟨_, bounded_coefficient_congr K ch complex_differentiable_iff_antilinear_zero jacobian_matrix_identity c h (a _ (mem_ball_self tendsto_inv_pow_at_top_zero)) j⟩
  obtain ⟨C, C0, hC⟩ := norm_sq_mul_pow_le_sum_of_squares (∑ i, ∑ l, ‖((1 : transform_compatible D.n ℂ)⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖z‖ + 1)
  obtain ⟨r, tendsto_inv_pow_at_top_zero, S, s1, s2⟩ := exists_local_coefficient_section C0 (K.cd y)
  have t1 : ∀ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ z) galois_valuation_estimate (𝓝 z) := fun z => tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ z))
  have t2 : ∀ l i, Tendsto (fun σ => ((c σ).h⁻¹ * K.B) l i) galois_valuation_estimate (𝓝 (((1 : transform_compatible D.n ℂ)⁻¹ * K.B) l i)) := fun l i =>
    (((continuous_id.matrix_mul continuous_const).matrix_elem l i).tendsto _).comp (((continuousAt_matrix_inv _
      (by rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto).comp t)
  have B := (((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => (t2 l i).norm).add
    (tendsto_finset_sum b fun z _ => (t1 z).norm)).eventually_le_const (lt_add_one _)).mono fun σ => hC _ σ
  have B₀ := hC 1 (.refl ℂ) (lt_add_one _).le
  let c₁ : RationalAndLocalMatrixData D := ⟨.refl ℂ, y, y, 1, 1, hy, hy, N.AnalyticDerivatives.identity_product_field_automorphism, one_ne_zero, by
    rw [mul_one, one_mul]; exact analytic_on_complex_ball.P.projection_projection_eq_inter hy⟩
  have u := (((jacobian_matrix_identity D K c₁).2.2.2.1 k f f (fx c₁ rfl rfl rfl rfl fun _ _ => rfl)).2.2.2.1 _).1
    (bounded_coefficient_congr K ch complex_differentiable_iff_antilinear_zero jacobian_matrix_identity c₁ h ((s1 _ B₀).1 _ (mem_ball_self tendsto_inv_pow_at_top_zero)) (s1 _ B₀).2)
  refine ⟨_, (u.and eventually_mem_nhdsWithin).and ((K.ana_103.2 y hy).tendsto.eventually (ball_mem_nhds _ tendsto_inv_pow_at_top_zero)),
    fun σ => S (exists_bounded_coeffs_of_mem_span K y f k (c σ).h σ) ∘ K.cd, (e.and B).mono fun σ ⟨⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩, a⟩ =>
      ⟨?_, fun x n => analytic_at_comp_coord K n.1.2 ((s1 _ a).1 _ n.2)⟩, (((s2 _ _ _ _ B B₀ fun w => tendsto_evaluation_of_pointwise t2 w fun u => t1 _).comp
        K.cd).mono fun x n => n.2).congr_right fun x n => (n.1.1.trans (by simp [c₁])).symm⟩
  have := bounded_coefficient_congr (k := k) K ch complex_differentiable_iff_antilinear_zero jacobian_matrix_identity (c σ) (e2 ▸ h) (S := S (exists_bounded_coeffs_of_mem_span K y f k (c σ).h σ)) (spe_100 ▸ (s1 _ a).1 _ (mem_ball_self tendsto_inv_pow_at_top_zero))
    (by rw [e1, e2, spe_100]; exact (s1 _ a).2)
  simpa only [finite_prime_condition_of_max_valuation_diff, one_pow, inv_one, one_mul, Function.comp_def] using this

end finite_scale_index.analytic_matrix_data.PrimeToLevelData
