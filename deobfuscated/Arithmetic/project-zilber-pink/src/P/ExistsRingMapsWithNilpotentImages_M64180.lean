import P.GradedFractionGenerators_M58596
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.Ab
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open SiegelGeometry (HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {κ : Type}

theorem sum_det_update_row_eq_det_mul_trace {n : Type} [Fintype n] [DecidableEq n] (A Z : Matrix n n ℂ) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = A.det * Z.trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  refine Eq.trans (b := (A * Z * adjugate A).trace) rfl ?_
  rw [trace_mul_comm, ← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
theorem tripotent_decomposition_transfer (lv : F.CanonicalHeights_1) {M M' k : ℕ} (d : M ∣ M') {f : complex_coordinate_condition D.n ℝ → ℂ} (h : D.OrthogonalTripotentDecomposition M k f) : D.OrthogonalTripotentDecomposition M' k f :=
  ⟨h.1, fun γ i => h.2 γ (((lv D M).1 γ).2 ((((lv D M').1 γ).1 i).imp_right fun a p q =>
    (Int.natCast_dvd_natCast.2 d).trans (a p q)))⟩
theorem tripotent_decomposition_mul {M k k' : ℕ} {f f' : complex_coordinate_condition D.n ℝ → ℂ} (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k' f') : D.OrthogonalTripotentDecomposition M (k + k') fun x => f x * f' x :=
  ⟨(intertwining_condition D).mul_mem h.1 h'.1, fun γ i y hy => by simp only [h.2 γ i y hy, h'.2 γ i y hy]; ring⟩
theorem tripotent_decomposition_coordinate [Fintype κ] {M k : ℕ} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.OrthogonalTripotentDecomposition M k fun x => θ x i) (A : Matrix κ κ ℂ) (i : κ) :
    D.OrthogonalTripotentDecomposition M k fun x => (A *ᵥ θ x) i :=
  ⟨pointwise_sum_mem Finset.univ fun j => (intertwining_condition D).smul_mem (h j).1 (A i j), fun γ a y hy => by
    beta_reduce
    rw [show θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • θ y from funext fun j => (h j).2 γ a y hy, mulVec_smul]; rfl⟩

def exists_ring_maps_with_nilpotent_images (α : transform_compatible D.n ℚ) (k : ℕ) (ϑ : κ → complex_coordinate_condition D.n ℝ → ℂ) (p : κ × κ) (x : complex_coordinate_condition D.n ℝ) : ℂ :=
  ϑ p.1 x * (ϑ p.2 (exists_positive_trace_ratio α *ᵥ x) / D.automorphy_factor_pow_ne_zero_and_continuous (α.map (Rat.cast : ℚ → ℂ)) x ^ k)

theorem max_101 (cn : smooth_continuity_condition_2) (sl : SL) (c : HomogeneousConePresentation D) {α : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D α) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
    (e : exists_positive_trace_ratio α *ᵥ y = y) (k : ℕ) {ϑ : κ → complex_coordinate_condition D.n ℝ → ℂ} (o : ∀ i, D.DifferentiablePointGerm (ϑ i)) {j : κ} (z : ϑ j y ≠ 0) (I : Fin (c.N + 1) → κ) :
    (exists_auxiliary_polynomial_degree_bound c (ϑ ∘ I) y ≠ 0 → exists_auxiliary_polynomial_degree_bound c (exists_ring_maps_with_nilpotent_images α k ϑ ∘ fun i => (I i, j)) y ≠ 0) ∧
      ∑ i, exists_auxiliary_polynomial_degree_bound c (exists_ring_maps_with_nilpotent_images α k ϑ ∘ Function.update (fun i => (I i, j)) i (j, I i)) y =
        exists_auxiliary_polynomial_degree_bound c (exists_ring_maps_with_nilpotent_images α k ϑ ∘ fun i => (I i, j)) y * (1 + (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace) := by
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 y hy
  obtain ⟨eventually_eq_of_equal_invariants, ana_103, tr⟩ := (sl D α h).2 c y hy
  have d := fun f (a : D.DifferentiablePointGerm f) => (((pull_differentiable_germ_iff c).1 a).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt
  obtain ⟨μ, mollify_support_and_fderiv⟩ : ∃ μ : (Fin c.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => 1 / D.automorphy_factor_pow_ne_zero_and_continuous (α.map (Rat.cast : ℚ → ℂ)) (c.pt v) ^ k) μ (c.cd y) :=
    ⟨_, d _ (differentiable_germ_div_pow (f := fun _ => 1) ((intertwining_condition D).one_mem).1 (automorphy_factor_mem cn _).1 (fun x hx => ((sl D α h).2 c x hx).1) k)⟩
  have polynomial_bound_transform := ana_103.differentiableAt.hasFDerivAt
  rw [← tr e]
  generalize fderiv ℂ (fun v => c.cd (exists_positive_trace_ratio α *ᵥ c.pt v)) (c.cd y) = T at polynomial_bound_transform ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / D.automorphy_factor_pow_ne_zero_and_continuous (α.map (Rat.cast : ℚ → ℂ)) y ^ k := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ one_div_ne_zero (pow_ne_zero k eventually_eq_of_equal_invariants)
  obtain ⟨l, hl⟩ : ∃ l : κ → _, l = fun i => fderiv ℂ (fun v => ϑ i (c.pt v)) (c.cd y) := ⟨_, rfl⟩
  have v0 : ∀ p, exists_ring_maps_with_nilpotent_images α k ϑ p y = ϑ p.2 y * s * ϑ p.1 y := fun p => by rw [exists_ring_maps_with_nilpotent_images, e, hs]; ring
  have v1 : ∀ p w, fderiv ℂ (fun v => exists_ring_maps_with_nilpotent_images α k ϑ p (c.pt v)) (c.cd y) w =
      ϑ p.2 y * s * l p.1 w + ϑ p.1 y * (ϑ p.2 y * μ w + s * l p.2 (T w)) := fun p w => by
    have a := (d _ (o p.1)).mul ((HasFDerivAt.comp (g := fun v => ϑ p.2 (c.pt v)) (g' := l p.2) (c.cd y)
      (by simp only [dot_product_singleton_words, e, hl]; exact d _ (o p.2)) polynomial_bound_transform).mul mollify_support_and_fderiv)
    rw [(a.congr_of_eventuallyEq (f₁ := fun v => exists_ring_maps_with_nilpotent_images α k ϑ p (c.pt v)) ((c.op.1.eventually_mem m1).mono fun v wed_100 => by
      simp only [exists_ring_maps_with_nilpotent_images, Pi.mul_apply, Function.comp, (c.bij.2 (exists_positive_trace_ratio α *ᵥ c.pt v) (h.2.2.2 _ (c.bij.1 v wed_100).1)).2.1,
        mul_one_div])).fderiv, hl, hs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Pi.mul_apply, Function.comp, dot_product_singleton_words, e]
    ring
  constructor
  · have := holds_after_finite_extension.AnalyticContinuation_1.wronskian_mul_common_factor (x := fun i => ϑ (I i) y) (x' := fun i => exists_ring_maps_with_nilpotent_images α k ϑ (I i, j) y) (l := fun i => l (I i))
      (l' := fun i => fderiv ℂ (fun v => exists_ring_maps_with_nilpotent_images α k ϑ (I i, j) (c.pt v)) (c.cd y)) (M := 1) (s := ϑ j y * s)
      (μ := fun w => ϑ j y * μ w + s * l j (T w)) (fun i => v0 _) fun i w => by rw [one_mulVec]; exact v1 _ w
    rw [det_one, mul_one, hl] at this
    exact fun a => this.trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero z s0)) a)
  · have := sum_det_update_row_eq_det_mul_trace (holds_after_finite_extension.AnalyticContinuation_1.exists_auxiliary_polynomial_degree_bound (fun i => exists_ring_maps_with_nilpotent_images α k ϑ (I i, j) y)
      fun i => fderiv ℂ (fun v => exists_ring_maps_with_nilpotent_images α k ϑ (I i, j) (c.pt v)) (c.cd y)) (holds_after_finite_extension.AnalyticContinuation_1.eval_sum_elim_eq_algebra_map_mul 1 (fun q => (s * l j (Pi.single q 1) +
        ϑ j y * μ (Pi.single q 1) - (ϑ j y * μ (T (Pi.single q 1)) + s * l j (T (T (Pi.single q 1))))) / (ϑ j y * s))
          (LinearMap.toMatrix' T.toLinearMap))
    rw [holds_after_finite_extension.AnalyticContinuation_1.row_mul_block_matrix] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg det (Matrix.ext fun p q => ?_)) (this.trans ?_)
    · rcases eq_or_ne p i with rfl | a
      · rw [updateRow_self, of_apply, of_apply, Function.comp_apply, Function.update_self]
        refine Fin.cases ?_ (fun q => ?_) q
        · simp only [Fin.cons_zero, v0]; ring
        · simp only [Fin.cons_succ, v0, v1, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
          field_simp
          ring
      · rw [updateRow_ne a, of_apply, Function.comp_apply, Function.update_of_ne a]; rfl
    · exact congrArg₂ (· * ·) rfl ((Fin.sum_univ_succ _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p _ =>
        (congrFun (mulVec_single_one (LinearMap.toMatrix' T.toLinearMap) p) p).symm.trans
          (congrFun (LinearMap.toMatrix'_mulVec _ _) p))))

theorem sum_eval_partial_derivatives (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (lv : F.CanonicalHeights_1) (m0 : integer_exponent_data) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) : dedekind_arithmetic_condition_68 :=
    fun D C σ α β y y' u a b complex_linear_part_basis antilinear_part_eq m un => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, -, transform_polynomial_pair⟩ := B.full
  have f1 : ∀ i, D.OrthogonalTripotentDecomposition 3 (k * 1) fun x => C.θ 3 x i := fun i =>
    (transform_polynomial_pair 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
  obtain ⟨A, exists_preimage_of_mem_degree_zero, li⟩ := C.lin 3 σ y y' u three_pos dvd_rfl m
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y hy).2
  obtain ⟨I', hI'⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y' hy').2
  obtain ⟨j, z⟩ := Function.ne_iff.1 (B.model.ne y hy)
  obtain ⟨M₁, p₁, s₁⟩ := (sl D α a).1 3 three_pos
  obtain ⟨M₂, p₂, s₂⟩ := (sl D β b).1 3 three_pos
  obtain ⟨M₃, p₃, s₃⟩ := un 3 three_pos
  let ϑ : _ ⊕ _ → complex_coordinate_condition D.n ℝ → ℂ := Sum.elim (fun i x => C.θ 3 x i) fun i x => (A⁻¹.map σ.symm *ᵥ C.θ 3 x) i
  let h_loc_19482 : _ ⊕ _ → complex_coordinate_condition D.n ℝ → ℂ := Sum.elim (fun i x => (A *ᵥ C.θ 3 x) i) fun i x => C.θ 3 x i
  have f2 : ∀ i, D.OrthogonalTripotentDecomposition 3 (k * 1) (ϑ i) ∧ D.OrthogonalTripotentDecomposition 3 (k * 1) (h_loc_19482 i) := Sum.rec (fun i => ⟨f1 i, tripotent_decomposition_coordinate f1 _ i⟩) fun i => ⟨tripotent_decomposition_coordinate f1 _ i, f1 i⟩
  have pa : ∀ x x', C.conjugate_orbit_condition σ u 3 x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, h_loc_19482 i x' = s * σ (ϑ i x) := fun x x' ⟨v, h1, h2⟩ => by
    obtain ⟨s, s0, e⟩ := (li x (C.wf _ _ _ _ h1).1).2 x' v h1 h2
    refine ⟨s, s0, Sum.rec (congrFun e) fun i => ?_⟩
    have := congrFun (congrArg (A⁻¹ *ᵥ ·) e) i
    simp only [mulVec_mulVec, nonsing_inv_mul A exists_preimage_of_mem_degree_zero.isUnit, one_mulVec, mulVec_smul] at this
    refine this.trans (congrArg (s * ·) ?_)
    simp [ϑ, mulVec, dotProduct]
  obtain ⟨s, s0, e⟩ := pa y y' ⟨u, m, fun _ _ => by simp⟩
  have z' : h_loc_19482 (.inl j) y' ≠ 0 := (e _).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 z))
  have p : 0 < 3 * M₁ * M₂ * M₃ := by positivity
  have d3 : 3 ∣ 3 * M₁ * M₂ * M₃ := ⟨M₁ * M₂ * M₃, by ring⟩
  have J := analytic_comparison_of_trace D C c σ y y' u _ _ _ (exists_ring_maps_with_nilpotent_images α (k * 1) ϑ) (exists_ring_maps_with_nilpotent_images β (k * 1) h_loc_19482) p d3 m
    (fun i => ⟨tripotent_decomposition_mul (tripotent_decomposition_transfer lv d3 (f2 i.1).1) (tripotent_decomposition_transfer lv ⟨3 * M₂ * M₃, by ring⟩ (s₁ _ _ (f2 i.2).1)),
      tripotent_decomposition_mul (tripotent_decomposition_transfer lv d3 (f2 i.1).2) (tripotent_decomposition_transfer lv ⟨3 * M₁ * M₃, by ring⟩ (s₂ _ _ (f2 i.2).2))⟩) fun x x' r => by
      have exi_145 := ((m0 D (graded_matrix_ring C) σ y y' u m).2.2.2 _ x x' p d3 r).1
      obtain ⟨s, s0, e⟩ := pa x x' (exi_145 3 d3)
      obtain ⟨t, t0, e'⟩ := pa _ _ (s₃ x x' (exi_145 _ (dvd_mul_left _ _)))
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ r.choose_spec.1
      have a1 := pow_ne_zero (k * 1) ((map_ne_zero σ).2 ((sl D α a).2 c x hx).1)
      refine ⟨s * t * (_ / _), mul_ne_zero (mul_ne_zero s0 t0) (div_ne_zero a1 (pow_ne_zero (k * 1) ((sl D β b).2 c x' hx').1)),
        funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, e, e', map_mul, map_div₀, map_pow]
      field_simp
  obtain ⟨a1, a2⟩ := max_101 cn sl c a hy complex_linear_part_basis (k * 1) (fun i => (f2 i).1.1.1) (j := .inl j) z fun i => .inl (I i)
  have blm_100 := (max_101 cn sl c b hy' antilinear_part_eq (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inl (I i)).2
  have a3 := (map_ne_zero σ).2 (a1 hI)
  have def_100 := right_ne_zero_of_mul ((J _ _).symm.trans_ne (mul_ne_zero a3
    ((max_101 cn sl c b hy' antilinear_part_eq (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inr (I' i)).1 hI')))
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    J (Function.update (fun i => (.inl (I i), .inl j)) i (.inl j, .inl (I i))) fun i => (.inl (I i), .inl j)
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, a2, blm_100, map_mul, map_add, map_one, mul_assoc, mul_comm (1 + _)] at this
  exact add_left_cancel (mul_left_cancel₀ def_100 (mul_left_cancel₀ a3 this))

end finite_scale_index.fib_100.Ab
