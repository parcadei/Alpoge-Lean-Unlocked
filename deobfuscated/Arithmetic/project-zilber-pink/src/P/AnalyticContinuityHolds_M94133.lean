import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma nested_eval_eq_eval_ring_hom {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : residue_weighted_subobject P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [residue_weighted_subobject, Polynomial.eval_map]

private lemma eval_rename_inl {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    residue_weighted_subobject (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = residue_weighted_subobject P (fun i => w (.inl i)) y := by
  simp only [residue_weighted_subobject, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma analytic_coordinate_sum_inl {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : has_polynomial_relation_on D (fun w i => a w (.inl i)) φ) : has_polynomial_relation_on D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [eval_rename_inl]
    exact hz w hw

private lemma eval_zero_of_dvd_pow {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : residue_weighted_subobject P w y = 0) : residue_weighted_subobject R w y = 0 := by
  rw [nested_eval_eq_eval_ring_hom] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma normal_form_polynomial_ne_zero {d ι : Type} (Q : BlockNormalFormConditions d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma normal_form_root_simple {d ι : Type} (Q : BlockNormalFormConditions d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : residue_weighted_subobject (Q.P j) w y = 0) :
    residue_weighted_subobject (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [nested_eval_eq_eval_ring_hom] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def BlockNormalFormConditions.comp {d ι κ : Type} (Q : BlockNormalFormConditions d ι) (f : κ → ι) : BlockNormalFormConditions d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma exists_nonvanishing_slice {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, complex_family_condition_1 u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨transform_germ_index, hua, h_loc_20700⟩ : ∃ transform_germ_index ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a transform_germ_index) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) transform_germ_index :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha transform_germ_index hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne h_loc_20700).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball transform_germ_index r, a u i0 = a transform_germ_index i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball transform_germ_index r).isPreconnected
      (fun v wed_100 => ((analyticAt_pi_iff.1 (ha v (hball v wed_100).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v wed_100 => hc v (hball v wed_100).2 (hball v wed_100).1) hu (mem_ball_self hr)
  have h0 := hG transform_germ_index hua (MvPolynomial.X i0 - MvPolynomial.C (a transform_germ_index i0)) (by
    filter_upwards [ball_mem_nhds transform_germ_index hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a transform_germ_index i0 + 1) h0
  simp at h1

theorem analytic_continuity_holds_1 : analytic_continuation_of_torsion_and_action := by
  intro analytic_geometry hN1 multivariate_polynomial_condition_85 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : right_index_finset g ⊕ (m ⊕ coordinate_linear_map_2 g × coordinate_linear_map_2 g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, has_polynomial_relation_on (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact analytic_coordinate_sum_inl (hP.coordinate_relation_on_ball p)
    · exact analytic_coordinate_sum_inl (hP.exists_polynomial_relation_of_etale j)
    · exact hP.matrix_entry_relation_on_ball e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := multivariate_polynomial_condition_85 (d1 ⊕ d2) (right_index_finset g ⊕ (m ⊕ coordinate_linear_map_2 g × coordinate_linear_map_2 g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, residue_weighted_subobject (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    eval_zero_of_dvd_pow (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, complex_family_condition_1 u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.analytic_comp_along_curve hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, h_le_3732, exists_normalized_moment_derivative⟩ :=
    exists_nonvanishing_slice hP.pos hP.analytic_comp_along_curve hG Q.ne (.inl i0)
  have scaled_root_bound : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), residue_weighted_subobject (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), residue_weighted_subobject (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    analytic_geometry (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (normal_form_root_simple Q j h_le_3732 (hQz j u1 hu1))
  choose y h_arg_12525 _ hyz h_loc_99 using scaled_root_bound
  have exi_115 : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ residue_weighted_subobject (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h_le_3732).and
      (Filter.eventually_all.2 fun j => (h_arg_12525 j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have h_cont_131 : ContinuousAt α u1 := (hP.analytic_on_ball u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp h_cont_131
    · exact ((analyticAt_pi_iff.1 (U.ana_103 _ (C.sub hW))) j).continuousAt.comp h_cont_131
    · have hco_100 : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [LocalSiegelChart.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.analytic_on_nhd _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.analytic_domain e.1 e.2 _ (C.sub hW)).continuousAt
      exact hco_100.comp h_cont_131
  have com_102 : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.analytic_comp_along_curve u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (h_loc_99 j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.analytic_comp_along_curve u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.analytic_comp_along_curve u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne exists_normalized_moment_derivative).and (Filter.eventually_all.2 com_102)))
  obtain ⟨δ, hδ, h_arg_5049⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := BlockNormalFormConditions.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    exists_congruent_lift_of_small_coordinates := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    analytic_at_orbit_coordinates :=
      { is_open_1 := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        ana_103 := fun u hu => hP.analytic_comp_along_curve u (h_arg_5049 u hu).1
        maps := fun u hu => (h_arg_5049 u hu).2.1
        ind := fun u hu => hG u (h_arg_5049 u hu).1 }
    sub := fun u hu => (h_arg_5049 u hu).1
    eventually_analytic_orbit_relation := fun u hu => ⟨i0, (h_arg_5049 u hu).2.2.1⟩
    analytic_sigma := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    analytic_xi := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    cyclic_subspace_estimate := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    analytic_polynomial_family_3 := fun p => ⟨Q.P (.inl p), normal_form_polynomial_ne_zero Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    exists_polynomial_relations_of_integral := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (h_arg_5049 u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end finite_scale_index.holds_after_finite_extension
