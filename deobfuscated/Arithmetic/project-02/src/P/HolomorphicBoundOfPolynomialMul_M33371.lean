import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds
open CategoryTheory AlgebraicGeometry SmoothCurve_1

namespace NumberFieldFinitePlace

theorem hol_100 {L : Type} [Field L] {C : Subring L} {x y : L} (h : subring_element_condition C x) (h' : subring_element_condition C y) :
    subring_element_condition C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem theta_coordinate_products (h : ArithmeticDescentHypotheses) {m : ℕ} (σ : Moc_100 m) : ∃ Φ : MarkedFamilyRationalFunctions, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.MatrixSplittingConditions E m),
    σ.BaseChangeCompatibility E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing_1 (τ.y j).exists_balanced_affine_rescaling} →
      ∃ w, Φ.pair_weight_condition Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.finite_index_test σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.number_field_valuation_test σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, exists_chart_for_parameter_fiber, hc⟩ := h.field_test σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, exists_unique_adic_variable_lift, eqn, hf, supp⟩ := h.scheme_ideal_test σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨relative_function_field_iff_valuation_patch_cover, n, n', s, r, mem_valuation_subring_of_monic⟩ := h.finite_index_bound_20 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := hol_100 (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, exists_chart_for_parameter_fiber⟩, Z, z, f, eqn⟩, n, n', s, r, 16, relative_function_field_iff_valuation_patch_cover, by norm_num, mem_valuation_subring_of_monic⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.valued_field_test σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := mem_valuation_subring_of_monic ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (witt_homogeneous_certificate.independence_bounds_of_model_lifting_jump.integral_scheme_condition _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (witt_homogeneous_certificate.independence_bounds_of_model_lifting_jump.integral_scheme_condition _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := core_data_of_valuation_growth.dedekind_domain_data_1 E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end NumberFieldFinitePlace

theorem is_adic_complete_mv_power_series (h : ArithmeticDescentHypotheses) : SmoothCurve_1.MonotoneChainCompleteness := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.tangent_finrank_eq_trdeg_of_adjoin_eq_top g m hyp
  choose Φ hΦ using fun i => NumberFieldFinitePlace.theta_coordinate_products h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end w_arith.UniformTestBounds
