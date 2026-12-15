import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticLieAlgebra
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem analytic_injective_derivative_estimate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (f : E → F) (a : E) (hf : AnalyticAt ℂ f a) (hi : ∀ v, fderiv ℂ f a v = 0 → v = 0) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ ∀ᶠ y in 𝓝 a, ψ (f y) = y := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ f a : E →ₗ[ℂ] F)
    (LinearMap.ker_eq_bot'.2 hi)
  let l' : F →L[ℂ] E := LinearMap.toContinuousLinearMap l
  have hφ : AnalyticAt ℂ (l' ∘ f) a := (l'.analyticAt _).comp hf
  have hd : fderiv ℂ (l' ∘ f) a = (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) := by
    rw [(l'.hasFDerivAt.comp a hf.differentiableAt.hasFDerivAt).fderiv]
    ext v
    exact LinearMap.congr_fun hl v
  have hs : HasStrictFDerivAt (l' ∘ f) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a := hd ▸ hφ.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hφ
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E E).symm (ContinuousLinearEquiv.refl ℂ E) := by
    rw [← hd, hp.fderiv_eq]; simp
  have ha : AnalyticAt ℂ (hs.localInverse (l' ∘ f) _ a) (l' (f a)) :=
    ⟨_, (hs.toOpenPartialHomeomorph (l' ∘ f)).hasFPowerSeriesAt_symm hs.mem_toOpenPartialHomeomorph_source hp h1⟩
  exact ⟨hs.localInverse (l' ∘ f) _ a ∘ l', ha.comp (l'.analyticAt _), hs.eventually_left_inverse⟩

theorem analytic_continuity_finite_dimensional {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (W : Set E) (f : E → F) (y : A → F) (a : A) (δ : ℝ) (hδ : 0 < δ)
    (hy : AnalyticOnNhd ℂ y (Metric.closedBall a δ)) (hcov : ∀ w ∈ Metric.closedBall a δ, ∃ x ∈ W, f x = y w)
    (nonvanishing_on_closed_ball_of_frequently : ∀ x ∈ W, ∀ᶠ x' in 𝓝 x, x' ∈ closure W → x' ∈ W)
    (hf : ∀ x ∈ W, AnalyticAt ℂ f x ∧ ∀ v, fderiv ℂ f x v = 0 → v = 0) :
    ∃ (w₀ : A) (ρ : ℝ) (β : A → E), 0 < ρ ∧ Metric.ball w₀ ρ ⊆ Metric.ball a δ ∧
      AnalyticOnNhd ℂ β (Metric.ball w₀ ρ) ∧ ∀ w ∈ Metric.ball w₀ ρ, β w ∈ W ∧ f (β w) = y w := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  have hloc : ∀ x, x ∈ W → ∃ N : Set E, N ∈ 𝓝[W] x ∧ N ⊆ W ∧ IsCompact N ∧
      ∃ ψ : F → E, ∀ x' ∈ N, AnalyticAt ℂ ψ (f x') ∧ ψ (f x') = x' := by
    intro x hx
    obtain ⟨ψ, h1, h2⟩ := analytic_injective_derivative_estimate f x (hf x hx).1 (hf x hx).2
    have h3 : ∀ᶠ x' in 𝓝 x, AnalyticAt ℂ ψ (f x') := (hf x hx).1.continuousAt.eventually h1.eventually_analyticAt
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((nonvanishing_on_closed_ball_of_frequently x hx).and (h3.and h2))
    refine ⟨Metric.closedBall x ε ∩ closure W, ?_, fun x' h => (hb h.1).1 h.2,
      (isCompact_closedBall x ε).inter_right isClosed_closure, ψ, fun x' h => (hb h.1).2⟩
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hε))
      (Filter.mem_of_superset self_mem_nhdsWithin subset_closure)
  choose! N hN using hloc
  obtain ⟨S, h_mem_603, hSc, hS⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := N) (s := W) fun x hx => (hN x hx).1
  let C : E → Set A := fun x => (Metric.closedBall a δ ∩ y ⁻¹' (f '' N x)) ∪ (Metric.ball a δ)ᶜ
  have hC : ∀ x ∈ S, IsClosed (C x) := by
    intro x hx
    obtain ⟨-, h2, h3, -⟩ := hN x (h_mem_603 hx)
    refine IsClosed.union ?_ Metric.isOpen_ball.isClosed_compl
    exact hy.continuousOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (h3.image_of_continuousOn fun x' h => (hf x' (h2 h)).1.continuousAt.continuousWithinAt).isClosed
  have key : ∀ w ∈ Metric.closedBall a δ, ∃ x ∈ S, y w ∈ f '' N x := by
    intro w hw
    obtain ⟨x', h1, h2⟩ := hcov w hw
    obtain ⟨x, hx, h3⟩ := Set.mem_iUnion₂.1 (hS h1)
    exact ⟨x, hx, x', h3, h2⟩
  have hU : ⋃ x ∈ S, C x = Set.univ := by
    refine Set.eq_univ_of_forall fun w => Set.mem_iUnion₂.2 ?_
    by_cases hw : w ∈ Metric.ball a δ
    · obtain ⟨x, hx, h⟩ := key w (Metric.ball_subset_closedBall hw)
      exact ⟨x, hx, Or.inl ⟨Metric.ball_subset_closedBall hw, h⟩⟩
    · obtain ⟨x, hx, -⟩ := key a (Metric.mem_closedBall_self hδ.le)
      exact ⟨x, hx, Or.inr hw⟩
  obtain ⟨w₀, hw1, exists_norm_reduction⟩ := (dense_biUnion_interior_of_closed hC hSc hU).exists_mem_open Metric.isOpen_ball
    ⟨a, Metric.mem_ball_self hδ⟩
  obtain ⟨x, hx, h_le_4175⟩ := Set.mem_iUnion₂.1 hw1
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds exists_norm_reduction) (mem_interior_iff_mem_nhds.1 h_le_4175))
  obtain ⟨-, h2, -, ψ, hψ⟩ := hN x (h_mem_603 hx)
  have combine_arithmetic_bounds : ∀ w ∈ Metric.ball w₀ ρ, ∃ x' ∈ N x, f x' = y w := fun w hw =>
    ((hb hw).2.resolve_right fun h => h (hb hw).1).2
  refine ⟨w₀, ρ, ψ ∘ y, hρ, fun w hw => (hb hw).1, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨x', h3, h4⟩ := combine_arithmetic_bounds w hw
    exact AnalyticAt.comp (h4 ▸ (hψ x' h3).1) (hy w (Metric.ball_subset_closedBall (hb hw).1))
  · obtain ⟨x', h3, h4⟩ := combine_arithmetic_bounds w hw
    have e : (ψ ∘ y) w = x' := by rw [Function.comp_apply, ← h4, (hψ x' h3).2]
    rw [e]; exact ⟨h2 h3, h4⟩

theorem eventually_symmetric_mem_domain {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∀ᶠ T' : WittCoordinateLift (g + r) in 𝓝 T, T'.IsSymm → T' ∈ theta_coordinate_value_pow_four_transform g r := by
  have hc : Continuous fun z : WittCoordinateLift (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((local_component_lifting z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((local_component_lifting T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        simpa [local_component_lifting] using hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)

theorem analytic_at_mv_polynomial_eval_of_coords {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → σ → ℂ} {w : E}
    (h : ∀ k, AnalyticAt ℂ (fun s => x s k) w) (P : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun s => eval (x s) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (h i)

theorem eval_smul_of_homogeneous {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = k := by
    have := h (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem vanishes_iff_of_homogeneous_elimination {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) {x y : σ → ℂ} (hp : HomogeneousEliminationData x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := hp
  rw [eval_smul_of_homogeneous h]; simp [hs]

abbrev matrix_coordinate_polynomial (G : ℕ) := Fin G → Fin G → ℂ
def con_100 (g r M : ℕ) (x : ℂ × matrix_coordinate_polynomial (g + r)) : (is_admissible_complex_matrix g r M → ℂ) × matrix_coordinate_polynomial (g + r) :=
  (fun k => x.1 * co M (Matrix.of x.2) k, fun i j => x.2 i j - x.2 j i)

theorem cone_analytic_and_derivative (evr_100 : vector_submodule_of_matrix) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (x : ℂ × matrix_coordinate_polynomial (g + r))
    (hs : x.1 ≠ 0) (hT : Matrix.of x.2 ∈ theta_coordinate_value_pow_four_transform g r) :
    AnalyticAt ℂ (con_100 g r M) x ∧ ∀ v, fderiv ℂ (con_100 g r M) x v = 0 → v = 0 := by
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ k, AnalyticAt ℂ (fun T' : matrix_coordinate_polynomial (g + r) => co M (Matrix.of T') k) x.2 := fun k =>
    ((evr_100 g r).1 _ hT).2.2.1 _
  have he : ∀ i j, AnalyticAt ℂ (fun x : ℂ × matrix_coordinate_polynomial (g + r) => x.2 i j) x := fun i j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (g + r) => ℂ) j).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (g + r) => Fin (g + r) → ℂ) i).comp
        (ContinuousLinearMap.snd ℂ ℂ (matrix_coordinate_polynomial (g + r))))).analyticAt x
  have ha : AnalyticAt ℂ (con_100 g r M) x :=
    AnalyticAt.prod (analyticAt_pi_iff.2 fun k => analyticAt_fst.mul ((co_mul_vec_eq_map_of_real_mul_vec k).comp analyticAt_snd))
      (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => (he i j).sub (he j i))
  refine ⟨ha, fun v wed_100 => ?_⟩
  have hd : HasDerivAt (fun t : ℂ => con_100 g r M (x + t • v)) 0 0 :=
    wed_100 ▸ ha.differentiableAt.hasFDerivAt.hasLineDerivAt v
  have hl : ∀ a b : ℂ, HasDerivAt (fun t : ℂ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
  have hsym : (Matrix.of v.2).IsSymm := by
    ext i j
    have h1 : HasDerivAt (fun t : ℂ => (con_100 g r M (x + t • v)).2 j i) 0 0 :=
      hasDerivAt_pi.1 (hasDerivAt_pi.1 ((ContinuousLinearMap.snd ℂ _ _).hasFDerivAt.comp_hasDerivAt 0 hd) j) i
    exact sub_eq_zero.1 (((hl (x.2 j i) (v.2 j i)).sub (hl (x.2 i j) (v.2 i j))).unique h1)
  have hk : ∀ k, v.1 * co M (Matrix.of x.2) k +
      x.1 * deriv (fun t : ℂ => co M (Matrix.of x.2 + t • Matrix.of v.2) k) 0 = 0 := by
    intro k
    have h1 : HasDerivAt (fun t : ℂ => (con_100 g r M (x + t • v)).1 k) 0 0 :=
      hasDerivAt_pi.1 ((ContinuousLinearMap.fst ℂ _ _).hasFDerivAt.comp_hasDerivAt 0 hd) k
    have h2 : HasDerivAt (fun t : ℂ => co M (Matrix.of x.2 + t • Matrix.of v.2) k) _ 0 :=
      (co_mul_vec_eq_map_of_real_mul_vec k).differentiableAt.hasFDerivAt.hasLineDerivAt v.2
    have h3 := ((hl x.1 v.1).mul h2).unique h1
    rw [h2.deriv]
    simpa using h3
  have h2 : Matrix.of v.2 = 0 := combine_algebra_blocks.scalar_eq_zero_of_tangent_relation _ hT _ (-v.1 / x.1) hsym fun k => by
    have := hk k
    field_simp
    linear_combination this
  obtain ⟨c, hc⟩ := (combine_algebra_blocks.off _ hT).2 none
  have h1 : v.1 = 0 := by
    have := hk (none, c)
    rw [h2] at this
    simpa [hc] using this
  exact Prod.ext h1 h2

theorem lift (L : ComplexMatrixIdentities) (B : ComplexMatrixHypotheses) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯)
    {𝔮 : Lie (g + r)} {p : WittCoordinateLift (g + r)} (hp : SmallRangeSequence 𝔮 p) {n : ℕ} (Y : (Fin n → ℂ) → is_admissible_complex_matrix g r M → ℂ)
    (hY : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0) (h0 : HomogeneousEliminationData (co M p) (Y 0))
    (hrel : ∀ P, Over F.Alg_100 P → eval (Y 0) P = 0 → ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval (Y w) P = 0)
    (U : Set (Fin n → ℂ)) (hU : U ∈ 𝓝 (0 : Fin n → ℂ)) :
    ∃ (w₀ : Fin n → ℂ) (ρ : ℝ) (β : (Fin n → ℂ) → WittCoordinateLift (g + r)), 0 < ρ ∧ Metric.ball w₀ ρ ⊆ U ∧
      (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball w₀ ρ)) ∧
      ∀ w ∈ Metric.ball w₀ ρ, SmallRangeSequence 𝔮 (β w) ∧ HomogeneousEliminationData (co M (β w)) (Y w) ∧ β w ∈ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) F.Alg_100 p := by
  have combine_algebra_blocks := B.adm_100 g r M c 𝒯 hg
  obtain ⟨-, -, h_loc_20176, nonvanishing_on_closed_ball_of_frequently⟩ := B.intermediate_field_matrix_2 g r M c 𝒯 hg 𝔮 p hp
  have h_loc_12790 : lie_subspace_compatible 𝔮 p := (((L.module_condition_1 g r).2.2 p hp.1).2.2.1 𝔮 hp).1
  obtain ⟨hlo_148, -, hclosed, -⟩ := L.analytic_continuity_2 g r 𝔮 p h_loc_12790
  have eva_108 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ k, co M p k ≠ 0 → Y w k ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : co M p k = 0
    · exact Eventually.of_forall fun _ h => absurd hk h
    · obtain ⟨s, hs, e⟩ := h0
      refine ((hY k).continuousAt.eventually_ne ?_).mono fun _ h _ => h
      rw [e]; exact mul_ne_zero hs hk
  have han : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ k, AnalyticAt ℂ (fun w => Y w k) w :=
    eventually_all.2 fun k => (hY k).eventually_analyticAt
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hU (eva_108.and han))
  have szp_100 : ∀ k (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ), P.IsHomogeneous k → Over F.Alg_100 P → eval (co M p) P = 0 →
      ∀ w ∈ Metric.closedBall (0 : Fin n → ℂ) δ, eval (Y w) P = 0 := fun k P hk hP h w hw =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun w => eval (Y w) P)
      (fun w hw => analytic_at_mv_polynomial_eval_of_coords (hb hw).2.2 P) (convex_closedBall _ _).isPreconnected
      (Metric.mem_closedBall_self hδ.le) (hrel P hP ((vanishes_iff_of_homogeneous_elimination hk h0).2 h)) hw
  let W : Set (ℂ × matrix_coordinate_polynomial (g + r)) := {x | x.1 ≠ 0 ∧ Matrix.of x.2 ∈ analytic_sequence_of_auxiliary_hypotheses 𝔮 p}
  obtain ⟨w₀, ρ, β, hρ, h1, h2, h3⟩ := analytic_continuity_finite_dimensional W (con_100 g r M) (fun w => (Y w, 0)) 0 δ hδ
    (fun w hw => (analyticAt_pi_iff.2 (hb hw).2.2).prod analyticAt_const)
    (fun w hw => by
      obtain ⟨⟨V, hV, hV'⟩, ho⟩ := combine_algebra_blocks.off p hp.1
      obtain ⟨T, hT, s, hs, e⟩ := nonvanishing_on_closed_ball_of_frequently (Y w)
        ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 fun a ha => (hb hw).2.1 _ (Finset.prod_ne_zero_iff.1 hV' a ha)⟩,
          fun o => (ho o).imp fun a ha => (hb hw).2.1 _ ha⟩ fun k P hk hP => by
        have hs := h_loc_20176 k P hk hP
        clear hk hP
        induction hs using Submodule.span_induction with
        | mem Q hQ => exact szp_100 k Q hQ.1 hQ.2.1 (hQ.2.2 p hlo_148) w hw
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul t a _ ha => rw [smul_eval, ha, mul_zero]
      refine ⟨(s, T), ⟨hs, hT⟩, Prod.ext e.symm ?_⟩
      funext i j
      exact sub_eq_zero.2 (hT.1.1.apply j i))
    (fun x hx => by
      have e1 : ∀ᶠ x' : ℂ × matrix_coordinate_polynomial (g + r) in 𝓝 x, x'.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hx.1
      have e2 : ∀ᶠ x' : ℂ × matrix_coordinate_polynomial (g + r) in 𝓝 x, (Matrix.of x'.2).IsSymm → Matrix.of x'.2 ∈ theta_coordinate_value_pow_four_transform g r :=
        continuous_snd.continuousAt.eventually (eventually_symmetric_mem_domain hx.2.1)
      refine (e1.and e2).mono fun x' h hx' => ⟨h.1, ?_⟩
      have spe_100 : Matrix.of x'.2 ∈ closure (analytic_sequence_of_auxiliary_hypotheses 𝔮 p) :=
        map_mem_closure (f := fun x : ℂ × matrix_coordinate_polynomial (g + r) => Matrix.of x.2) continuous_snd hx' fun y hy => hy.2
      have finite_prime_condition_of_max_valuation_diff : IsClosed {T : WittCoordinateLift (g + r) | T.IsSymm} := isClosed_eq continuous_id.matrix_transpose continuous_id
      exact hclosed _ (h.2 (closure_minimal (fun T hT => hT.1.1) finite_prime_condition_of_max_valuation_diff spe_100)) spe_100)
    (fun x hx => cone_analytic_and_derivative B.hB1 combine_algebra_blocks x hx.1 hx.2.1)
  refine ⟨w₀, ρ, fun w => Matrix.of (β w).2, hρ, fun w hw => (hb (Metric.ball_subset_closedBall (h1 hw))).1,
    fun i j w hw => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_snd.comp (h2 w hw)) i) j, fun w hw => ?_⟩
  obtain ⟨⟨hs, hT⟩, e⟩ := h3 w hw
  have to_homogeneous_elimination_data : HomogeneousEliminationData (co M (Matrix.of (β w).2)) (Y w) := ⟨(β w).1, hs, (congrArg Prod.fst e).symm⟩
  refine ⟨⟨hT.1, hp.2.1, by simpa using (exists_uniform_bound_of_small_sq_integral 𝔮).add_mem hT.2 hp.2.2⟩, to_homogeneous_elimination_data, hT.1, ?_⟩
  rintro f ⟨k, P, hk, hP, rfl⟩ hf
  exact (vanishes_iff_of_homogeneous_elimination hk to_homogeneous_elimination_data).1 (szp_100 k P hk hP hf w (Metric.ball_subset_closedBall (h1 hw)))

end is_admissible_matrix.AnalyticLieAlgebra
