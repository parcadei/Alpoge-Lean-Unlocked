module
public import P.AddTwoLeWindow_M25119
public import P.PeriodMapVariableTheta_M49094

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.PolynomialRelations_11 Fintype
open scoped Nat

namespace composite_growth_bound

variable {g M : ℕ}

private theorem add_two_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (add_two_le_window hG _))

private theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_iterate_of_prime_power_window_3 hG k _

private theorem mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem pow_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem factorial_pow_dvd_factorial_mul_1 (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem card_derivation_conditions_le_frame : card (Der_100 g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem aeval_quotient_mk {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end composite_growth_bound

open composite_growth_bound

public theorem composite_growth_le : composite_growth_bound := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : Num_100 G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (iterate_le_iterate_of_le_2 hG hi s).trans (hGG'.2 s)
  have h_loc_9611 := hs.level
  set N := (G^[25] s)!
  have lie_103 : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (add_two_le_window hG s).trans (by simpa using iterate_le_iterate_of_le_2 hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.deg_101.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have h_loc_1758 : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (iterate_le_iterate_of_le_2 hG (by norm_num) s)
  have hlo_126 : (G^[25] s)! ∣ N := dvd_rfl
  have hle_103 : T.c ∣ N := Nat.dvd_factorial T.constant_coeff_pos_of_quadratic (hs.deg_101.1.trans (by omega))
  have eval2_smul_of_is_homogeneous : ∀ k, coordinate_tuple_condition_1 (T.polynomial_level_index_type N k) (period_scalar_of_rank_data_1 (g := g) M) :=
    fun k => period_scalar_algebra_condition_1 hG hA hL hs lie_103 h_loc_1758 k
  obtain ⟨σ, h_loc_4598, h_loc_6959, h_loc_23633⟩ := exists_period_endomorphism g
  choose B h_arg_2666 h_arg_2107 using fun k => T.exists_cone_coordinates_2 lie_103 hN2 k
  have B' := fun k => (T.nonempty_period_coefficient_algebra lie_103 hN2 k).some
  choose P h_loc_13041 hPc h_mem_1051 h_loc_542 using fun k => (B k).exists_period_derivation_model hM h2
  choose P' h_loc_23956 h_loc_4824 h_arg_1028 h_monic_46 using fun k => (B' k).exists_period_derivation_model hM h2
  have h_loc_12147 := fun k => T.period_condition_of_coordinate_derivations hM h2 ht lie_103 hN2 k (P' k) (h_loc_23956 k)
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
  let w : T.cone.θ ⊕ T.cone.η → T.cone.generated_field_subalgebra := fun l => T.cone.coordinate_ring_quotient_mk (X l)
  have h_loc_15996 : ∀ F, aeval w F = T.cone.coordinate_ring_quotient_mk F := aeval_quotient_mk T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.generated_field_subalgebra) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, h_loc_15996 F⟩
  have log_height_le_of_size_bound : weighted_tuple_condition_1 s (Sum.elim (fun l => algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (w l))
      (period_scalar_of_rank_data_1 (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.deg_101.2.1
  have hH : ∀ k, Bounded_1 s (T.ch k) := hs.filtered_piece_le_homogeneous_image.2.2.1
  have h_ne_zero_173 : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.polynomial_ne_zero_1 k (Ideal.Quotient.eq_zero_iff_mem.1 ((h_loc_15996 _).symm.trans h))
  have h_loc_21879 : ∀ m k, T.exists_denominator_of_polynomial_relation m k = (m : T.cone.generated_field_subalgebra) * aeval w (T.ch k) := fun m k => by
    rw [h_loc_15996]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.exists_denominator_of_polynomial_relation N k = (N : T.cone.generated_field_subalgebra) * aeval w (T.ch k) := h_loc_21879 N
  have h_mem_816 := fun k => polynomial_generators_lift T.polynomial_algebra_map_injective w hw (period_scalar_of_rank_data_1 (g := g) M)
    (characteristic_ideal_ne_zero M) hG hA log_height_le_of_size_bound hκ T.ch hH h_ne_zero_173 lie_103 h_loc_1758 (T.exists_denominator_of_polynomial_relation N) hD hV
    (fun k => (B k).rank_implies_polynomial_point) eval2_smul_of_is_homogeneous k
  have h_loc_12189 : ∀ k, IsNoetherianRing (T.polynomial_level_index_type N k) := fun k => by
    have := T.is_localization_away_denominator lie_103 k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.exists_denominator_of_polynomial_relation N k)) _ inferInstance
  have h_loc_10773 := fun k m (hm : G^[20] s ≤ m) =>
    haveI := h_loc_12189 k
    witt_growth_base_change (characteristic_ideal_ne_zero M) (B k).rank_implies_polynomial_point (eval2_smul_of_is_homogeneous k)
      fun B' _ _ => h_mem_816 k B' 0 m hm
  have : IsDomain T.cone.generated_field_subalgebra := Function.Injective.isDomain _ T.polynomial_algebra_map_injective
  have hpos := finrank_pos_of_coord_ne_zero T.polynomial_algebra_map_injective c₀ (characteristic_ideal_ne_zero M c₀) (G^[20] s)
  have hr := fun k => (finrank_cutoff_base_change (y := period_scalar_of_rank_data_1 (g := g) M) (m := G^[20] s)
    T.polynomial_algebra_map_injective (T.denominator_ne_zero_1 lie_103 k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (Der_100 g M) ≤ s := card_derivation_conditions_le_frame.trans (by omega)
  have hrank : Module.finrank T.cone.generated_field_subalgebra (local_sq_error_cutoff_estimate T.cone.generated_field_subalgebra (period_scalar_of_rank_data_1 (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrank_le_card_pow (B := T.cone.generated_field_subalgebra) (period_scalar_of_rank_data_1 (g := g) M) (G^[20] s)
    have h2 : card (Der_100 g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (pow_le_of_prime_power_window hG (le_iterate_of_prime_power_window_3 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.weighted_norm_mul_le l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.weighted_norm_mul_le d F) = 0 := fun F hF d => by
    rw [h_loc_15996] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.eventually_filtration_succ_eq F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have h_le_6587 : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact add_two_le_window hG _
  obtain ⟨L, d, V, l, h_le_610, hds, h_le_2148, h_le_8551, hls⟩ := polynomial_generators_relation T.polynomial_algebra_map_injective w hw
    (period_scalar_of_rank_data_1 (g := g) M) (characteristic_ideal_ne_zero M) hG hA log_height_le_of_size_bound hκ T.ch hH h_ne_zero_173 lie_103 hlo_126 (T.exists_denominator_of_polynomial_relation N) hD
    T.cone.weighted_norm_mul_le hwt hgr σ (fun l => T.weighted_homogeneous_substitution h_loc_23633 (isWeightedHomogeneous_X ℤ T.cone.weighted_norm_mul_le l)) (h_loc_4598 M)
    (t := Sum.inl) (fun _ => rfl) hlo_136 (G^[20] s + 2) h_le_6587 (fun k => h_loc_10773 k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := iterate_le_iterate_of_le_2 hG (by norm_num) s
  choose reduction_of_canonical_height_hypotheses h_ne_zero_677 h_arg_12258 h_loc_9509 using fun k => polynomial_generators_specialization T.polynomial_algebra_map_injective w hw
    (period_scalar_of_rank_data_1 (g := g) M) (characteristic_ideal_ne_zero M) hG hA log_height_le_of_size_bound hκ T.ch hH h_ne_zero_173 lie_103 h_loc_1758 (T.exists_denominator_of_polynomial_relation N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [h_loc_23956, h_loc_13041]) (by rw [h_loc_4824, hPc]) (by rw [h_arg_1028, h_mem_1051]) c₀ ((h_loc_12147 k).2 c₀)
    (h_loc_12147 k).1 (B' k).rank_implies_polynomial_point (fun _ h_ne_224 => (B' k).exists_adjoined_element_of_proper hM c₀ h_ne_224.ne_top) (h_mem_816 k)
    (h_loc_10773 k _ le_rfl) (hr k) (l k) V h_le_610 (fun j γ => (h_le_2148 j γ).1) (h_le_8551 k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, h_le_3771, h_loc_5482⟩ := period_generating_point_data hG hA hL hs lie_103 h_loc_1758 k (P k)
        (h_loc_13041 k) (hPc k) (h_mem_1051 k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, h_le_3771, ?_⟩
      refine (congrArg (fun x : T.cone.generated_field_subalgebra => algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) x ^ e *
        (period_scalar_of_rank_data_1 M c₀ ^ (G^[20] s + 2) * (P k).field E j (relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) β /
          period_scalar_of_rank_data_1 M c₀ ^ G^[20] s))) (h_loc_21879 m' k).symm).trans (h_loc_5482.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.generated_field_subalgebra => algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) x *
        relation_term_combination (period_scalar_of_rank_data_1 (g := g) M) γ) (h_loc_15996 (C γ)).symm
  have h_loc_23315 : ∏ k, reduction_of_canonical_height_hypotheses k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => h_arg_12258 k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (factorial_pow_dvd_factorial_mul_1 _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.deg_101.2.1.trans (le_iterate_of_prime_power_window_3 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (mul_le_prime_power_window hG h1).trans h2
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
      den_ne_zero := T.denominator_ne_zero_1 lie_103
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
      order := G^[20] s
      frobenius_lift_approximation := h_mem_816
      rank := Module.finrank T.cone.generated_field_subalgebra (local_sq_error_cutoff_estimate T.cone.generated_field_subalgebra (period_scalar_of_rank_data_1 (g := g) M) (G^[20] s)) - 1
      projective := fun k => h_loc_10773 k _ le_rfl
      finrank_eq := hr
      padic_coordinate_eval := fun j γ => T.cone.coordinate_ring_quotient_mk (V j γ)
      degree_growth_parameter_bound := d
      local_eq_of_bound := fun j γ => T.weighted_homogeneous_substitution h_loc_23633 (h_le_2148 j γ).2
      form := l
      coefficient_bound_5 := fun k j γ => (h_le_8551 k j γ).trans (congrArg _ (h_loc_15996 _))
      local_polynomial_condition_3 := hls
      reduction_of_canonical_height_hypotheses := ∏ k, reduction_of_canonical_height_hypotheses k
      independent := fun k A _ x hx => h_loc_9509 k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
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
      polynomial_instance := fun k => T.formally_smooth_of_dvd lie_103 hN₀ k
      univariate_coordinate_grading := fun k f => Classical.choice (T.cone_coordinate_relation lie_103 hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), h_loc_23315, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      index_equiv_1 := Equiv.refl _
      den_eq := fun _ => rfl
      index_equiv_2 := Equiv.refl _
      scaled_minor_formula := fun _ => rfl
      swap_index_equiv := Equiv.refl _
      localized_derivation_coordinates := fun _ => rfl
      exists_marked_curve_family := fun f i => T.index_equiv_3.symm (T.frame_equiv f.1 i)
      frame_eq := fun _ _ => rfl
      local_compatibility := h_loc_23633
      reduction_prod_pos := (Finset.prod_pos fun k _ => h_ne_zero_677 k : 0 < ∏ k, reduction_of_canonical_height_hypotheses k)
      source_eq_1 := rfl
      target_eq_1 := rfl
      parameter_eq_1 := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := composite_growth_bound.framed_cone_even_level_descent T hM h2 lie_103 hN2 hle_103 hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end w_arith.AbelianHeights_1.GradedOperatorExpansion
