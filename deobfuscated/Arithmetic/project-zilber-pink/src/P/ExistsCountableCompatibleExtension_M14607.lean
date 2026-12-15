import P.Cone_M39946

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticLieAlgebra
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def combined_directional_data (K : Subfield ℂ) : Prop := ∀ (κ : Type) [Fintype κ] (N : ℕ) (x : κ → ℂ) (j : Fin N → κ),
  AlgebraicIndependent K (fun i => x (j i)) →
  (∀ k, IsAlgebraic (Algebra.adjoin K (Set.range fun i => x (j i))) (x k)) →
  ∃ Y : (Fin N → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
    (∀ i, ∀ᶠ w in 𝓝 (0 : Fin N → ℂ), Y w (j i) = x (j i) + w i) ∧
    ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 → ∀ᶠ w in 𝓝 (0 : Fin N → ℂ), eval₂ K.subtype (Y w) P = 0

theorem exists_countable_compatible_extension (K : Subfield ℂ) {κ : Type} [Fintype κ] {n : ℕ} (x : κ → ℂ) (j : Fin n → κ)
    (h : AlgebraicIndependent K fun i => x (j i)) : ∃ (N : ℕ) (j' : Fin N → κ) (e : Fin n → Fin N),
    (∀ i, j' (e i) = j i) ∧ (AlgebraicIndependent K fun i => x (j' i)) ∧
      ∀ k, IsAlgebraic (Algebra.adjoin K (Set.range fun i => x (j' i))) (x k) := by
  classical
  let P : ℕ → Prop := fun N => ∃ (j' : Fin N → κ) (e : Fin n → Fin N), (∀ i, j' (e i) = j i) ∧
    AlgebraicIndependent K fun i => x (j' i)
  have hb : ∀ N, P N → N ≤ Fintype.card κ := by
    rintro N ⟨j', -, -, h'⟩
    simpa using Fintype.card_le_of_injective j' fun a b e => h'.injective (by simp only [e])
  have hn : P n := ⟨j, id, fun _ => rfl, h⟩
  obtain ⟨j', e, h1, h2⟩ : P (Nat.findGreatest P (Fintype.card κ)) := Nat.findGreatest_spec (hb n hn) hn
  refine ⟨_, j', e, h1, h2, fun k => ?_⟩
  by_contra hk
  have h3 := ((h2.option_iff_transcendental (x k)).2 hk).comp (finSuccEquiv _) (finSuccEquiv _).injective
  have h4 : P (Nat.findGreatest P (Fintype.card κ) + 1) := by
    refine ⟨fun i => (finSuccEquiv _ i).elim k j', fun i => (e i).succ, fun i => by simp [h1], ?_⟩
    convert h3 using 1
    funext i
    simp only [Function.comp_apply]
    cases finSuccEquiv _ i <;> rfl
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hb _ h4) h4

theorem theta_coordinate_products {K : Subfield ℂ} (integral_and_residue_independent : combined_directional_data K) {κ : Type} [Fintype κ] {n : ℕ} (x : κ → ℂ) (j : Fin n → κ)
    (h : AlgebraicIndependent K fun i => x (j i)) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 → ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  obtain ⟨N, j', e, h1, h2, h3⟩ := exists_countable_compatible_extension K x j h
  obtain ⟨Y, a1, a2, a3, le_one_sub_inv_mul⟩ := integral_and_residue_independent κ N x j' h2 h3
  have he : Function.Injective e := fun a b E => h.injective (by simp only [← h1, E])
  let ι : (Fin n → ℂ) →L[ℂ] Fin N → ℂ := ContinuousLinearMap.pi fun l =>
    ∑ i, if e i = l then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i else 0
  have hι : ∀ w i, ι w (e i) = w i := fun w i => by
    simp only [ι, ContinuousLinearMap.pi_apply, he.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ContinuousLinearMap.proj_apply]
  have ht : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  refine ⟨fun w => Y (ι w), fun k => ?_, by simp only [map_zero, a2], fun i => ?_, fun P hP => ht.eventually (le_one_sub_inv_mul P hP)⟩
  · exact AnalyticAt.comp_of_eq (a1 k) (ι.analyticAt 0) (map_zero ι)
  · refine (ht.eventually (a3 (e i))).mono fun w hw => ?_
    rw [h1, hι] at hw
    exact hw

theorem one_matrix_action {G : ℕ} (T : WittCoordinateLift G) : arithmeticAction_1 (1 : GermExpressionBound G).1 T = T := by
  have : ((1 : GermExpressionBound G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction_1, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem coordinate_image_eq_eval_monomial {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') :
    compare_compatible_matrix_images α x i = eval x (monomial (α i) (1 : ℂ)) := by
  rw [eval_monomial, one_mul]; rfl

theorem homogeneous_coordinate_smul {κ κ' : Type} (α : κ' → κ →₀ ℕ) (s : ℂ) (x : κ → ℂ) (i : κ') :
    compare_compatible_matrix_images α (s • x) i = s ^ (α i).degree * compare_compatible_matrix_images α x i := by
  rw [coordinate_image_eq_eval_monomial, coordinate_image_eq_eval_monomial, eval_smul_of_homogeneous (isHomogeneous_monomial _ rfl)]

theorem theta_differentiable_at (L : ComplexMatrixIdentities) (B : ComplexMatrixHypotheses) {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    {i₀ : Fin D.n} (h0 : D.θ T i₀ ≠ 0) (i : Fin D.n) :
    DifferentiableAt ℂ (fun T' : matrix_coordinate_polynomial (g + r) => D.θ (Matrix.of T') i / D.θ (Matrix.of T') i₀) T ∧
    ∀ Δ : matrix_coordinate_polynomial (g + r), Matrix.of Δ ∈ eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g 𝔲) T →
      fderiv ℂ (fun T' : matrix_coordinate_polynomial (g + r) => D.θ (Matrix.of T') i / D.θ (Matrix.of T') i₀) T Δ = 0 := by
  have ha : ∀ i, AnalyticAt ℂ (fun T' : matrix_coordinate_polynomial (g + r) => D.θ (Matrix.of T') i) T := fun i => by
    simp only [dist_le_of_observable_family_close.θ, coordinate_image_eq_eval_monomial]
    exact analytic_at_mv_polynomial_eval_of_coords (x := fun T' : matrix_coordinate_polynomial (g + r) => co M (Matrix.of T')) (fun k => ((B.hB1 g r).1 _ hT).2.2.1 _) _
  have hd := ((ha i).div (ha i₀) h0).differentiableAt
  refine ⟨hd, fun Δ hΔ => ?_⟩
  obtain ⟨O, Φ, Ξ, c⟩ := L.admissible_continuity g r _ T (((L.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).2.1
  obtain ⟨def_101, -, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := c.op
  obtain ⟨y, hy⟩ := ((c.tan 0 matrix_criterion_of_valuation_reduction).2 _).1 (parameter_product_le_1.symm ▸ hΔ)
  have hΦ : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => c.ana_103 i j 0 matrix_criterion_of_valuation_reduction).differentiableAt
  have e0 : (fun i j => Φ 0 i j) = (T : matrix_coordinate_polynomial (g + r)) := parameter_product_le_1
  have h1 := HasFDerivAt.comp (f := fun w i j => Φ w i j) 0 (e0.symm ▸ hd.hasFDerivAt) hΦ.hasFDerivAt
  have h2 : HasFDerivAt ((fun T' : matrix_coordinate_polynomial (g + r) => D.θ (Matrix.of T') i / D.θ (Matrix.of T') i₀) ∘ fun w i j => Φ w i j)
      (0 : (Fin (dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲) T) → ℂ) →L[ℂ] ℂ) 0 := by
    refine (hasFDerivAt_const (D.θ T i / D.θ T i₀) 0).congr_of_eventuallyEq ?_
    filter_upwards [def_101.mem_nhds matrix_criterion_of_valuation_reduction] with w hw
    have hw' : Φ w ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T := cubic_threshold_le ▸ Set.mem_image_of_mem Φ hw
    obtain ⟨s, hs, e⟩ := (D.sep T hT _ hw'.1).2 ⟨1, Subgroup.one_mem _, _, hw', (one_matrix_action _).symm⟩
    change compare_compatible_matrix_images D.α (co M (Φ w)) i / compare_compatible_matrix_images D.α (co M (Φ w)) i₀ = compare_compatible_matrix_images D.α (co M T) i / compare_compatible_matrix_images D.α (co M T) i₀
    rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]
  have h3 := congrArg (fun l => l y) (h1.unique h2)
  have hy' : Δ = fderiv ℂ (fun w i j => Φ w i j) 0 y := hy
  rw [hy']
  rw [e0] at h3
  exact h3

theorem analytic_matrix_of_complex_data (integral_and_residue_independent : combined_directional_data F.Alg_100) (L : ComplexMatrixIdentities) (K : AdmissibleMatrixHypotheses) (B : ComplexMatrixHypotheses) : analytic_chart_derivative_condition := by
  intro g r M c 𝒯 hg 𝔲 D 𝔮 _ p hp
  obtain ⟨-, hq, -⟩ := B.group_admissibility g r M c 𝒯 hg 𝔲 D
  obtain ⟨hsub, -, hq⟩ := hq F.Alg_100
  have htd : D.total_degree_aeval_le_sq p = exi_111 F.Alg_100 (D.θ p) := (hq p hp.1).2.2.1 (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hθ : D.θ p ≠ 0 := D.model.ne p hp.1
  obtain ⟨i₀, hi₀⟩ : ∃ i, D.θ p i ≠ 0 := Function.ne_iff.1 hθ
  obtain ⟨j, hj⟩ := ((K.hRK _ _ F.Alg_100 _ _ hθ hθ).1 i₀ hi₀ (D.total_degree_aeval_le_sq p)).1 htd.le
  obtain ⟨Y, a1, a2, a3, le_one_sub_inv_mul⟩ := theta_coordinate_products integral_and_residue_independent (Sum.elim (fun i => D.θ p i / D.θ p i₀) (co M p))
    (fun l => Sum.inl (j l)) hj
  have frame_residual : (fun k => Y 0 (.inr k)) = co M p := by rw [a2]; rfl
  have hU : ∀ᶠ w in 𝓝 (0 : Fin (D.total_degree_aeval_le_sq p) → ℂ), compare_compatible_matrix_images D.α (fun k => Y w (.inr k)) i₀ ≠ 0 ∧ ∀ l,
      compare_compatible_matrix_images D.α (fun k => Y w (.inr k)) (j l) = (D.θ p (j l) / D.θ p i₀ + w l) * compare_compatible_matrix_images D.α (fun k => Y w (.inr k)) i₀ := by
    refine Eventually.and ?_ (eventually_all.2 fun l => ?_)
    · simp only [coordinate_image_eq_eval_monomial]
      refine (analytic_at_mv_polynomial_eval_of_coords (x := fun w k => Y w (.inr k)) (fun k => a1 _) _).continuousAt.eventually_ne ?_
      rw [← coordinate_image_eq_eval_monomial, frame_residual]; exact hi₀
    · have ev : ∀ x : Fin D.n ⊕ is_admissible_complex_matrix g r M → ℂ, eval₂ F.Alg_100.subtype x
          (rename Sum.inr (monomial (D.α (j l)) 1) - X (.inl (j l)) * rename Sum.inr (monomial (D.α i₀) 1)) =
          compare_compatible_matrix_images D.α (fun k => x (.inr k)) (j l) - x (.inl (j l)) * compare_compatible_matrix_images D.α (fun k => x (.inr k)) i₀ := fun x => by
        rw [eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, eval₂_rename, eval₂_monomial, eval₂_monomial, map_one,
          one_mul, one_mul]
        rfl
      filter_upwards [a3 l, le_one_sub_inv_mul _ ((ev _).trans (sub_eq_zero.2 (div_mul_cancel₀ _ hi₀).symm))] with w h1 h2
      rw [ev, h1] at h2
      exact sub_eq_zero.1 h2
  obtain ⟨w₀, ρ, β, hρ, evr_100, blm_100, def_100⟩ := lift L B hg hp (fun w k => Y w (.inr k)) (fun k => a1 _)
    ⟨1, one_ne_zero, by rw [one_smul]; exact frame_residual⟩ (fun P hP h => by
      obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map F.Alg_100.subtype) :=
        mem_range_map_iff_coeffs_subset.2 fun t ht => by
          obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 ht
          exact ⟨⟨_, hP m⟩, rfl⟩
      have := le_one_sub_inv_mul (rename Sum.inr Q) (by rw [eval₂_rename, ← a2, ← eval_map]; exact h)
      refine this.mono fun w hw => ?_
      rw [eval₂_rename, ← eval_map] at hw
      exact hw) _ hU
  have hm : ∀ w ∈ Metric.ball (0 : Fin (D.total_degree_aeval_le_sq p) → ℂ) ρ, w₀ + w ∈ Metric.ball w₀ ρ := fun w hw => by
    simpa [dist_eq_norm] using hw
  have han : ∀ i j, AnalyticOnNhd ℂ (fun w => β (w₀ + w) i j) (Metric.ball 0 ρ) := fun i j w hw =>
    AnalyticAt.comp (g := fun w => β w i j) (f := fun w => w₀ + w) (blm_100 i j _ (hm w hw)) (analyticAt_const.add analyticAt_id)
  have hq : ∀ w ∈ Metric.ball w₀ ρ, D.θ (β w) i₀ ≠ 0 ∧
      ∀ l, D.θ (β w) (j l) / D.θ (β w) i₀ = D.θ p (j l) / D.θ p i₀ + w l := fun w hw => by
    obtain ⟨s, hs, e⟩ := (def_100 w hw).2.1
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := evr_100 hw
    have e' : (fun k => Y w (.inr k)) = s • co M (β w) := e
    simp only [e', homogeneous_coordinate_smul] at u1 mem_subfield_of_algebraic_sequence
    have n0 : D.θ (β w) i₀ ≠ 0 := right_ne_zero_of_mul u1
    refine ⟨n0, fun l => (div_eq_iff n0).2 (mul_left_cancel₀ (pow_ne_zero (D.α i₀).degree hs) ?_)⟩
    have := mem_subfield_of_algebraic_sequence l
    rw [(D.hom (j l) i₀).1] at this
    exact this.trans (mul_left_comm _ _ _)
  refine ⟨fun w => β (w₀ + w), ρ, hρ, han, fun w hw => ?_⟩
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := def_100 _ (hm w hw)
  refine ⟨c1, ⟨curve_point_vanishing_of_fiber_hypotheses.1, fun f hf => curve_point_vanishing_of_fiber_hypotheses.2 f (hsub hf)⟩, fun y hy => funext fun l => ?_⟩
  obtain ⟨t1, t2⟩ := theta_differentiable_at L B D c1.1 (hq _ (hm w hw)).1 (j l)
  have hβ : DifferentiableAt ℂ (fun w i j => β (w₀ + w) i j) w :=
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => han i j w hw).differentiableAt
  have h1 := HasFDerivAt.comp (f := fun w i j => β (w₀ + w) i j) w t1.hasFDerivAt hβ.hasFDerivAt
  have h2 : HasFDerivAt ((fun T' : matrix_coordinate_polynomial (g + r) => D.θ (Matrix.of T') (j l) / D.θ (Matrix.of T') i₀) ∘
      fun w i j => β (w₀ + w) i j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (D.total_degree_aeval_le_sq p) => ℂ) l) w := by
    refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (D.total_degree_aeval_le_sq p) => ℂ) l).hasFDerivAt (x := w)).const_add
      (D.θ p (j l) / D.θ p i₀ + w₀ l)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with w' hw'
    exact ((hq _ (hm w' hw')).2 l).trans (add_assoc _ _ _).symm
  exact (congrArg (fun m => m y) (h1.unique h2)).symm.trans (t2 _ hy)

end is_admissible_matrix.AnalyticLieAlgebra
