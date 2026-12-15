module
public import P.PeriodFractionMapAlgebraMap_M94049
public import P.AevalScaledAlgebraMapOfHomogeneous_M44348
public import P.ExistsChartEvaluationOfNeZero_M34674

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1 TensorProduct

variable {g M : ℕ}

theorem exists_sum_weighted_components {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.derivation_of_vanishes_on_base {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem period_degree_mul_singleton (M : ℕ) (e : Der_100 g M) (j : Fin g) :
    period_degree_condition 1 (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M e) :=
  ⟨fun τ => theta_partial_derivative {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem period_degree_sq : period_degree_condition 2 (distinguished_polynomial_index g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem PeriodCoefficientAlgebra.exists_null_coordinate_outside_proper_ideal {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) (a₀ : Der_100 g M) {𝔪 : Ideal B} (h_ne_224 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra szp_100
  push Not at szp_100
  refine h_ne_224 (eq_top_iff.2 (T.polynomial_data_eq_1 a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact szp_100 a

theorem PeriodCoefficientAlgebra.exists_adjoined_element_of_proper {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M)
    (T : PeriodCoefficientAlgebra g M c B) (a₀ : Der_100 g M) {𝔪 : Ideal B} (h_ne_224 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (period_scalar_of_rank_data_1 (g := g) M)) →ₐ[B] B,
      s ⟨period_scalar_of_rank_data_1 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.exists_null_coordinate_outside_proper_ideal a₀ h_ne_224
  obtain ⟨s, u, hs⟩ := T.affine_chart_of_ideal_span hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem PeriodCoefficientAlgebra.exists_chart_evaluation_of_ne_zero {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M)
    (T : PeriodCoefficientAlgebra g M c B) (a₀ : Der_100 g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.exists_adjoined_element_of_proper hM a₀ (RingHom.ker_ne_top x)
  exact w_arith.AbelianHeights_1.exists_chart_evaluation_of_ne_zero (characteristic_ideal_ne_zero M) x s a₀ hs
theorem GeneratingPointData.generating_point_of_deriv_eq {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : GeneratingPointData B ν g y)
    (P' : GeneratingPointData (index_lattice B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (exists_chart_for_parameter_fiber B y c)) (h : P'.is_admissible_coordinate c) : P.is_admissible_coordinate c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.chart_condition_descends_1 (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace FramedConeData

variable (T : FramedConeData g M)

structure SmoothHomogeneousFamily (N : ℕ) (F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g) where
  index_equiv_1 : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.exists_denominator_of_polynomial_relation N (index_equiv_1 i)
  index_equiv_2 : F.rank_condition_eq ≃ Der_100 g M
  scaled_minor_formula : ∀ E, F.minor E = T.cone.coordinate_ring_quotient_mk (T.D (index_equiv_2 ∘ E))
  swap_index_equiv : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  localized_derivation_coordinates : ∀ f, F.jacobian f = T.cone.coordinate_ring_quotient_mk (T.cone.W (swap_index_equiv f))
  exists_marked_curve_family : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.coordinate_ring_quotient_mk (X (.inl (exists_marked_curve_family f i)))
  local_compatibility : ∀ (d : ℕ) (G : polynomial_index_space_1 g), period_degree_condition d G → F.scale (period_algebra_map g G) = 2 ^ d * period_algebra_map g G
  reduction_prod_pos : 0 < F.reduction_of_canonical_height_hypotheses
  source_eq_1 : F.unit_value_1 = 1
  target_eq_1 : F.zero_value = 2
  parameter_eq_1 : F.vanishing_1 = matrix_size_bound_3 g

theorem period_derivation_algebra_map (j : Fin g) (r : T.cone.generated_field_subalgebra) :
    period_coord_derivation j (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact period_derivation_fraction_eq_zero j _

theorem exists_smooth_homogeneous_family (hS : curve_open_pair_data.polynomial_tensor_condition_1) (hM : 0 < M) (h2 : 2 ∣ M) (ht : level_algebraic_relation_condition g M) :
    ∃ (N : ℕ) (F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.SmoothHomogeneousFamily N F) := by
  classical
  obtain ⟨N, hN, hN2, eval2_smul_of_is_homogeneous⟩ := T.period_scalar_algebra_condition hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, h_loc_4598, h_loc_6959, h_loc_23633⟩ := exists_period_endomorphism g
  choose B h_arg_2666 h_arg_2107 using fun k => T.exists_cone_coordinates_2 hN hN2 k
  have B' := fun k => (T.nonempty_period_coefficient_algebra hN hN2 k).some
  choose P h_loc_13041 hPc h_mem_1051 h_loc_542 using fun k => (B k).exists_period_derivation_model hM h2
  choose P' h_loc_23956 h_loc_4824 h_arg_1028 h_monic_46 using fun k => (B' k).exists_period_derivation_model hM h2
  have h_loc_12147 := fun k => T.period_condition_of_coordinate_derivations hM h2 ht hN hN2 k (P' k) (h_loc_23956 k)
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (Der_100 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.generated_field_subalgebra, ∃ (D : ℕ) (c : ℕ → T.cone.generated_field_subalgebra),
      (∀ d, σ (algebraMap _ (period_scalar_algebra g) (c d)) = 2 ^ d * algebraMap _ (period_scalar_algebra g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := exists_sum_weighted_components T.cone.weighted_norm_mul_le G
    refine ⟨D, fun d => T.cone.coordinate_ring_quotient_mk (weightedHomogeneousComponent T.cone.weighted_norm_mul_le d G),
      fun d => T.weighted_homogeneous_substitution h_loc_23633 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have hlo_136 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).polynomial_data_eq_1 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.index_equiv_3.symm a, (h_arg_2107 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', h_mem_816, h_loc_10773, hrank, wed_100, hlm, hsplit, hind⟩ :=
    graded_decomposition_of_noetherian_action (R := T.cone.generated_field_subalgebra) (K := period_scalar_algebra g) (ι := Der_100 g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.polynomial_algebra_map_injective σ hsum (period_scalar_of_rank_data_1 M)
      (characteristic_ideal_ne_zero M) (h_loc_4598 M) c₀ (T.exists_denominator_of_polynomial_relation N) (T.denominator_ne_zero_1 hN)
      (fun a => T.cone.coordinate_ring_quotient_mk (X (.inl a)))
      (fun a => by
        have h := T.weighted_homogeneous_substitution h_loc_23633 (isWeightedHomogeneous_X ℤ T.cone.weighted_norm_mul_le (Sum.inl a))
        rwa [show T.cone.weighted_norm_mul_le (Sum.inl a) = 1 from rfl, pow_one] at h)
      hlo_136 P P' (fun k j f => by rw [h_loc_23956, h_loc_13041]) (fun k => by rw [h_loc_4824, hPc]) (fun k => by rw [h_arg_1028, h_mem_1051])
      (fun k => (h_loc_12147 k).2 c₀) eval2_smul_of_is_homogeneous (fun k => (h_loc_12147 k).1) (fun k => (B k).rank_implies_polynomial_point)
      (fun k => (B' k).rank_implies_polynomial_point)
      (fun k _ h_ne_224 => (B' k).exists_adjoined_element_of_proper hM c₀ h_ne_224.ne_top)
  let F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g :=
    { index_type := Der_100 g M
      rank_condition_eq := Der_100 g M
      Open := Fin T.r
      CommonFormallyEtaleHypersurfaceChart := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := polynomial_grid g
      injective := T.polynomial_algebra_map_injective
      scale := σ
      exists_sum := hsum
      coord := period_scalar_of_rank_data_1 M
      selected_coordinate_ne_zero_of_minor_ne_zero := characteristic_ideal_ne_zero M
      local_condition_eq := h_loc_4598 M
      origin := c₀
      den := T.exists_denominator_of_polynomial_relation N
      den_ne_zero := T.denominator_ne_zero_1 hN
      exists_power_bound := fun k => ⟨4 ^ g, T.weighted_homogeneous_substitution h_loc_23633 (by
        simpa using (isWeightedHomogeneous_C T.cone.weighted_norm_mul_le (N : ℤ)).mul (T.weighted_homogeneous k))⟩
      deriv := fun j => Derivation.derivation_of_vanishes_on_base (period_coord_derivation j) (T.period_derivation_algebra_map j)
      index_eq := period_generator M
      volume := period_scalar_1 g T.c
      minor := fun E => T.cone.coordinate_ring_quotient_mk (T.D E)
      unit_value_1 := 1
      zero_value := 2
      local_chart_condition := h_loc_6959
      coordinate_condition_1 := fun e j => h_loc_23633 1 _ (period_degree_mul_singleton M e j)
      polynomial_relation_2 := by
        rw [period_scalar_1, map_mul, map_natCast, h_loc_23633 2 _ period_degree_sq]
        ring
      polynomial_eq_1 := P
      local_polynomial_condition_4 := h_loc_13041
      parameter_condition := hPc
      mem_chart := h_mem_1051
      local_specialization := fun k E => by rw [h_loc_542]; exact h_arg_2666 k E
      smooth := eval2_smul_of_is_homogeneous
      faithful := fun k a => GeneratingPointData.generating_point_of_deriv_eq Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [h_loc_23956, h_loc_13041]) a (eval2_smul_of_is_homogeneous k a) ((h_loc_12147 k).2 a)
      eventually_filtration_succ_eq := fun k => (B k).rank_implies_polynomial_point
      order := n
      frobenius_lift_approximation := h_mem_816
      rank := rk
      projective := h_loc_10773
      finrank_eq := hrank
      padic_coordinate_eval := v
      degree_growth_parameter_bound := d
      local_eq_of_bound := wed_100
      form := l
      coefficient_bound_5 := hlm
      local_polynomial_condition_3 := hsplit
      reduction_of_canonical_height_hypotheses := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).exists_chart_evaluation_of_ne_zero hM c₀ x
      frame := fun f i => T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm (T.frame_equiv f.1 i))))
      jacobian := fun f => T.cone.coordinate_ring_quotient_mk (T.cone.W f.1)
      vanishing_1 := matrix_size_bound_3 g
      componentwise_identity := fun f i => by
        have h := T.weighted_homogeneous_substitution h_loc_23633 (isWeightedHomogeneous_X ℤ T.cone.weighted_norm_mul_le (Sum.inl (T.index_equiv_3.symm (T.frame_equiv f.1 i))))
        rwa [show T.cone.weighted_norm_mul_le (Sum.inl (T.index_equiv_3.symm (T.frame_equiv f.1 i))) = 1 from rfl, pow_one] at h
      frame_condition := fun f => by
        have h := T.weighted_homogeneous_substitution h_loc_23633 (T.cone.weighted_homogeneous_2 f.1)
        rwa [T.k₁_eq] at h
      polynomial_instance := fun k => T.formally_smooth_of_dvd hN hN₀ k
      univariate_coordinate_grading := fun k f => Classical.choice (T.cone_coordinate_relation hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    index_equiv_1 := Equiv.refl _
    den_eq := fun _ => rfl
    index_equiv_2 := Equiv.refl _
    scaled_minor_formula := fun _ => rfl
    swap_index_equiv := Equiv.refl _
    localized_derivation_coordinates := fun _ => rfl
    exists_marked_curve_family := fun f i => T.index_equiv_3.symm (T.frame_equiv f.1 i)
    frame_eq := fun _ _ => rfl
    local_compatibility := h_loc_23633
    reduction_prod_pos := hN'
    source_eq_1 := rfl
    target_eq_1 := rfl
    parameter_eq_1 := rfl }⟩⟩

end FramedConeData

end w_arith.AbelianHeights_1
