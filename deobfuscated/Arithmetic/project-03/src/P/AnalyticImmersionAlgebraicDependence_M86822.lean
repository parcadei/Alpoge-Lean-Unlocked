import P.WittUnitFamily_M60988
import P.AnalyticAtMvPolynomialEval_M92640
import P.GradedFractionGenerators_M52646
import P.AnalyticAtLinearApplyOfLocalSum_M96908

namespace ComplexArithmetic.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem exists_nonzero_witt_denominator (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ coordinate_image U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : WittUnitFamily I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ coordinate_image U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, analytic_complexity_bound⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.exi_130 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [eval_aeval_eq_eval_comp]
    exact hP u hu c
  have complex_coordinate_admissibility : ∀ z ∈ coordinate_image U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition, galois_extension_condition_3, CoordinateDifferentiation⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := exists_nonzero_separable_specialization_factor has_maximal_galois_displacement weighted_value_condition
  obtain ⟨u₀, h_mem_1062⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_mem_1062)
  obtain ⟨D₂, D2, projective_line_zero_count⟩ := analytic_complexity_bound (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_mem_1062, 1, (one_smul _ _).symm⟩)
  choose D₃ G number_field_extension_property hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have padic_field_derivation : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => number_field_extension_property i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have h_analytic_45 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => analytic_at_mv_polynomial_eval (y j) z).prod (analytic_at_mv_polynomial_eval g z)
  have coordinate_matrix : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (analytic_at_mv_polynomial_eval D _).comp analyticAt_fst
  have analytic_at_of_det_ne_zero : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (analytic_at_nested_eval (G i) p).div (coordinate_matrix _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (preconnected_separable_root_locus has_maximal_galois_displacement weighted_value_condition (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ coordinate_image U f} := by
    have matrix_reduction_of_auxiliary_bounds : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (analytic_at_of_det_ne_zero p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(is_closed_coordinate_image h).preimage matrix_reduction_of_auxiliary_bounds, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := CoordinateDifferentiation _ _ p2
    obtain rfl : Ψ z = p := Prod.ext determinant_product_equations_of_fintype unit_equation_ratio_height_le
    obtain ⟨u, hu, c, rfl⟩ : z ∈ coordinate_image U f := inv z map_zeta_ratio_inv_action p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (projective_line_zero_count _ map_zeta_ratio_inv_action (by simp))
    have := analytic_cone_composition_1 h hs hu c0 (h_analytic_45 _) (analytic_at_nested_eval Q _) (by
      rw [fderiv_eval_vertical]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (analytic_at_of_det_ne_zero _ p1).differentiableAt
      (fun z hz => galois_extension_condition_3 z (complex_coordinate_admissibility z hz)) (by
        filter_upwards [((coordinate_matrix D _).comp (h_analytic_45 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (complex_coordinate_admissibility z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hp p.2.2
    show Φ p.1 ∈ coordinate_image U f
    rwa [← determinant_product_equations_of_fintype, inv z (complex_coordinate_admissibility z map_zeta_ratio_inv_action) (determinant_product_equations_of_fintype ▸ p.2.1)]
  refine ⟨D, padic_field_derivation, fun z hz e => ?_⟩
  have ne : ∃ z ∈ coordinate_image U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact padic_field_derivation (d1 D ((hI _).2 fun z hz => (eval_aeval_eq_eval_comp y z D).trans (c z hz)))
  obtain ⟨z₀, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, determinant_product_equations_of_fintype, galois_extension_condition_3 z₀ (complex_coordinate_admissibility z₀ map_zeta_ratio_inv_action)⟩, by
    show Φ (Ψ z₀) ∈ coordinate_image U f
    rwa [inv z₀ (complex_coordinate_admissibility z₀ map_zeta_ratio_inv_action) determinant_product_equations_of_fintype]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, galois_extension_condition_3 z hz⟩

open Filter Topology in
theorem Cone.analytic_immersion_algebraic_dependence (h : Cone U f) {v : ι → ℂ} (wed_100 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ coordinate_image U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ coordinate_image U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, vanishing_product_on_coordinate_image h⟩
  clear_value I
  have h_mem_671 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have complex_coordinate_admissibility : ∀ z ∈ coordinate_image U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := exists_witt_unit_family I
  obtain ⟨D, padic_field_derivation, hD⟩ := exists_nonzero_witt_denominator h hI hU hy
  obtain ⟨h_loc_230, hη⟩ : ∃ h_loc_230, h_loc_230 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q has_maximal_galois_displacement _ galois_extension_condition_3 CoordinateDifferentiation using hy.2.1
  have weierstrass_coordinate_data : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (coordinate_image U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_loc_230 1}) := by
    choose C hC using fun i => exists_uniform_root_bound_1 (has_maximal_galois_displacement (X i)) h_loc_230
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((is_closed_coordinate_image h).inter (Metric.isClosed_closedBall.preimage weierstrass_coordinate_data)) fun z hz i _ => ?_
    have := galois_extension_condition_3 (X i) z (complex_coordinate_admissibility z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ coordinate_image U f, (fun j => eval z (y j)) = h_loc_230 ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (weierstrass_coordinate_data.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_loc_230, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have matrix_reduction_of_auxiliary_bounds : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_loc_230 :=
          ((analytic_at_nested_eval (Q g) (h_loc_230, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((frequently_eval_ne_zero padic_field_derivation h_loc_230).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_loc_230, η ∈ Metric.ball h_loc_230 (min ε 1) from Metric.ball_mem_nhds h_loc_230 δ0) (matrix_reduction_of_auxiliary_bounds.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, galois_extension_condition_3 g v h_mem_671, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := exists_nearby_root_2 ((has_maximal_galois_displacement g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (has_maximal_galois_displacement g).natDegree_map])
        obtain ⟨z, map_zeta_ratio_inv_action, rfl, rfl⟩ := CoordinateDifferentiation g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z map_zeta_ratio_inv_action a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_loc_230, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ coordinate_image U f | (fun j => eval z (y j)) = h_loc_230}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_loc_230)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := galois_extension_condition_3 (X i) z (complex_coordinate_admissibility z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((has_maximal_galois_displacement _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ coordinate_image U f)
  choose i hi using ne
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩⟩)
    (by simp)] at unit_equation_ratio_height_le
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) unit_equation_ratio_height_le.symm

end ComplexArithmetic.K
