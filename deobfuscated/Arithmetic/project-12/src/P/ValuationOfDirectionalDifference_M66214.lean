import P.FieldRangeLeOfRatiosGenerate_M16527

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F}
  {u θ η : Fin 4 → F} {B : Set F} {T : (F → F) → (F → F) → Set F} {C : RootedValuationFamily D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
omit [IsAlgClosed K] [CharZero F] in
theorem BoundaryClosedFlags.weight_lt_of_boundary_bound {norm_sq_mul_pow_le_sum_of_squares : C.V → Prop} {A : DualDerivationBasis C → Prop} (R : BoundaryClosedFlags C norm_sq_mul_pow_le_sum_of_squares A) (f : (F → F) → F) {Y : Γ} (pol_105 : Y ≠ 0)
    (hY : sum_109 Y = 0) (hT : ∀ e, f (det_linear_evaluations_eq_det_mul_det C e) ∈ IsTerm C e) (hC : ∀ x, ¬ norm_sq_mul_pow_le_sum_of_squares x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).wei_121 (f ((C.S x).δ d)) →
      (C.S x).wei_121 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).wei_121 (f ((C.S x).δ d)))
    (hB : ∀ e : DualDerivationBasis C, norm_sq_mul_pow_le_sum_of_squares e.1 → A e → W C e (f (det_linear_evaluations_eq_det_mul_det C e)) < Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (f (det_linear_evaluations_eq_det_mul_det C e)))) (e : DualDerivationBasis C) (h : A e) :
    W C e (f (det_linear_evaluations_eq_det_mul_det C e)) < Y := by
  have k := R.le f pol_105 hY hT (fun x a d d' b c => hC x a d d' b c.le) (fun e a b => mem_102 _ _ hY (hB e a b).le) hN
  refine (k e h).lt_of_ne fun z => ?_
  obtain ⟨e', a, b⟩ := (R.top f hY hT hC k).valuation_eq_one_and_power_bound ⟨h, z⟩
  exact (hB e' a b.1).ne b.2
namespace ScaledDerivationConditions
variable (h : ScaledDerivationConditions E u θ η C t) (hz : ∀ x m, AffineRelationSystem u m (C.S x).wei_121 → (C.S x).wei_121 (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) ≤ t ^ 12)
include h
omit [IsAlgClosed K] in
theorem integral_base_of_positive_level (x : C.V) : (C.S x).wei_121 4 < t := by
  rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h.two]; exact mul_lt_of_lt_one_left h.adjoint_relation_of_comparison h.affine_height_le_of_pullback_vanishes
include hz
omit [IsAlgClosed K] in
theorem derivation_ratio_bound {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) {y : F} (p : WittCoordinateLift E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.S x).wei_121 y) :
    (C.S x).wei_121 (y ^ 7 * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ)) ≤ (C.S x).wei_121 8 := by
  have k := hz x m a
  rw [map_mul, mixed_monomial_reconstruction, map_div₀, map_mul, map_pow, p.g1, p.g2, mul_one, one_pow, div_one, p.exists_uniform_factorial_threshold, ← map_mul, ← h.sum_vanishes_iff_on_uniqueness_sets x] at k
  refine le_of_pow_le_pow_left₀ four_ne_zero zero_le' ?_
  rw [← map_pow, ← map_pow]
  exact ((congrArg (C.S x).wei_121 (by ring)).trans_le k).trans_eq (congrArg (C.S x).wei_121 (by norm_num))
omit [IsAlgClosed K] in
theorem valuation_of_directional_difference {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) {y : F} (p : WittCoordinateLift E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.S x).wei_121 y) (d d' : (C.S x).Dir) :
    (C.S x).wei_121 (weighted_polynomial_submodule_of_lattice_pairs E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d') 1 - weighted_polynomial_submodule_of_lattice_pairs E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) 1) ≤ t ∧
    (C.S x).wei_121 (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * (distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d') - distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d)) ^ 4) < t ^ 4 ∧
    (y = 1 → (C.S x).wei_121 (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d') - NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d)) < t) ∧
    (C.S x).wei_121 (mutual_dependence_and_separation_1 E (derivation_bound_of_galois m u) ((C.S x).δ d') - mutual_dependence_and_separation_1 E (derivation_bound_of_galois m u) ((C.S x).δ d)) ≤ t * max 1 ((C.S x).wei_121 (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 0 3)) := by
  obtain ⟨c, c0, hc⟩ := h.sc
  obtain ⟨φ, hφ⟩ := base_valuation_error_le (C.S x) d d'
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := p.shift (h.derivation_ratio_bound hz a p) (δ := (C.S x).δ d) (δ' := (C.S x).δ d') (φ := φ / ι c) fun g => by
    rw [hc, Derivation.smul_apply, Algebra.smul_def, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero _).2 c0)]
    exact hφ g
  rw [h.two] at a1 le_one_sub_inv_mul
  refine ⟨a1, ?_, fun z => (a3 z).trans_lt (h.integral_base_of_positive_level x), le_one_sub_inv_mul⟩
  rw [map_mul, p.exists_uniform_factorial_threshold, ← map_mul, show (28 : ℕ) = 7 * 4 from rfl, pow_mul, ← mul_pow, map_pow]
  exact pow_lt_pow_left₀ (a2.trans_lt (h.integral_base_of_positive_level x)) zero_le' four_ne_zero
theorem normalized_minor_values {e : DualDerivationBasis C} (a : AffineRelationSystem u m (W C e)) : W C e (intertwining_condition E (derivation_bound_of_galois m u)) = 1 ∧ W C e (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3) = 1 := by
  obtain ⟨y, p⟩ := h.field_range_le_of_ratios_generate a.up
  have a1 := h.coordinate_weight_eq_one e (by decide) p.p1
  have a3 := h.coordinate_weight_eq_one (m := m) e (i := 2) (j := 1) (by decide) ((congrArg (C.S e.1).wei_121 (by simp only [zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; ring)).trans_le
    ((C.S e.1).wei_121.map_sub_le p.p2 p.p1))
  have k : W C e (-(mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3 * mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 2 3 * (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 2 3 - mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3))) = 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, a1, h.coordinate_weight_eq_one e (by decide) p.p2, one_mul, one_mul, ← a3]
    simp only [mul_vec_mem_valuation_ring, sub_sub_sub_cancel_right]
  exact ⟨((W C e).map_eq_of_sub_lt ((directional_lt_of_order_zero _ _ order_one_of_is_big_o ((p.valuation_intertwining_error_le (h.derivation_ratio_bound hz a.up p)).trans_lt p.two)).trans_eq k.symm)).trans k, a1⟩
omit [IsAlgClosed K] [CharZero F] hz in
theorem valuation_bound_of_derivation_basis {e : DualDerivationBasis C} {v : Valuation F Γ} {z f : F} {n : ℕ} (c : DerivationPlaceConditions E u θ η C m e v z n) (hf : f ∈ tendsto_coeff_sum_smul E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e))
    {Y : Γ} (pol_105 : Y ≠ 0) (hY : sum_109 Y = 0) (a : W C e f = Y) : v f = 1 :=
  valuation_linear_fraction_eq_one c.pl (fun z => pol_105 (by rw [← a, z, map_zero])) ((c.tm _ (h.mem_term_of_equivariance e m hf)).1.symm.trans ((congrArg sum_109 a).trans hY))
theorem derivation_ratio_integral {e : DualDerivationBasis C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : DerivationPlaceConditions E u θ η C m e v z n) (a : AffineRelationSystem u m (W C e)) :
    det_linear_evaluations_eq_det_mul_det C e (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) / bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 ∈ v.valuationSubring ∧ v (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) ^ 4) ≤ 1 ∧
      (n ≠ 0 → v (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) ^ 4) = 1 → n = 8) := by
  have x0 : det_linear_evaluations_eq_det_mul_det C e (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) / bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0))]; exact c.hd _
  obtain ⟨r, hr, e0⟩ := dvd_of_common_eval_zero (c.hd (gaussian_twist_jet E (derivation_bound_of_galois m u)))
  obtain ⟨b, evr_100, b', blm_100, e1⟩ := c.reg.derivation_expansion_with_integral_remainder (fun z => by simpa [z] using (h.normalized_minor_values hz a).1) hr (zero_mem _)
    (by linear_combination e0) x0
  have := lead (X := distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e)) c.pl c.ht c.reg.deriv_adjoint_exponential (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm (neg_mem c.reg.commute_or_bounded_common_multiple.2.1) evr_100 blm_100
    (by rwa [c.reg.toIsHypersurfacePresentation.exists_commuting_adjoint_operator]) c.or
  exact ⟨x0, this.1, this.2.1⟩
omit [IsAlgClosed K] in
theorem level_coordinate_comparison {x : C.V} (a : TranslatedFrame u (C.S x)) (m : Fin 4) : WittLiftValuationData E (C.S x) (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.q x) := by
  have b := h.toUnitRatioConditions.bounded_doubled_coordinates a
  have g : ∀ i, bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) i = -u (derivation_bound_of_galois m id i) / u (derivation_bound_of_galois m id 3) := fun i => by rw [bilinear_mem_span_of_mem_span, reindex_apply_2 u m i, reindex_apply_2 u m 3]
  refine ⟨h.derivation_tower_empty_tail b m, h.derivation_ratio_bound hz (b.projective_chart_valuation_estimate m) (h.derivation_tower_empty_tail b m), C.frob x, ?_, fun d => ?_, fun i => ?_, ?_⟩
  · choose s k hk using h.hs x
    exact ⟨fun i => s (derivation_bound_of_galois m id i) (derivation_bound_of_galois m id 3), fun i => k (derivation_bound_of_galois m id i) (derivation_bound_of_galois m id 3), fun d i => by
      rw [reindex_apply_2 θ m i, reindex_apply_2 θ m 3, reindex_apply_2 η m i, reindex_apply_2 η m 3]; exact hk _ _ d⟩
  · rw [g, g, g]
    exact ⟨h.hH x b d _ _ _ (derivation_coordinates_pairwise_distinct m _ _ (by decide)) (derivation_coordinates_pairwise_distinct m _ _ (by decide)) (derivation_coordinates_pairwise_distinct m _ _ (by decide)),
      h.hH x b d _ _ _ (derivation_coordinates_pairwise_distinct m _ _ (by decide)) (derivation_coordinates_pairwise_distinct m _ _ (by decide)) (derivation_coordinates_pairwise_distinct m _ _ (by decide))⟩
  · obtain ⟨⟨c1, e1⟩, -⟩ := h.matrix_reduction_of_auxiliary_bounds (derivation_bound_of_galois m id i)
    obtain ⟨⟨c2, e2⟩, -⟩ := h.matrix_reduction_of_auxiliary_bounds (derivation_bound_of_galois m id 3)
    exact ⟨c1 - c2, by rw [reindex_apply_2 θ m i, reindex_apply_2 θ m 3, e1, e2, map_sub]⟩
  · obtain ⟨i, j, -, c⟩ := a
    have k : ∀ m i : Fin 4, derivation_bound_of_galois m id (derivation_bound_of_galois m id i) = i := by decide
    exact ⟨derivation_bound_of_galois m id i, derivation_bound_of_galois m id j, by rw [reindex_apply_2 u m (derivation_bound_of_galois m id i), reindex_apply_2 u m (derivation_bound_of_galois m id j), k, k]; exact c⟩
theorem absolute_value_bound_of_fg (hw : ∀ e m, WeightedIrreducibilityBounds u m (W C e) → W C e (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) ≤ t ^ 12) : False := by
  have N := h.toUnitRatioConditions
  haveI := C.finite
  have d0 := fun x => (N.differentiable_on_fderiv_apply x).some
  obtain ⟨x0, embedding_weights_of_nonreal_conjugates, top⟩ := Set.exists_max_image {x | TranslatedFrame u (C.S x)}
    (fun x => max t ((C.S x).wei_121 (NondegenerateAdjointRepresentation E u θ η ((C.S x).δ (d0 x))))) (Set.toFinite _) (N.mv.elim fun e a => ⟨e.1, a⟩)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max t ((C.S x0).wei_121 (NondegenerateAdjointRepresentation E u θ η ((C.S x0).δ (d0 x0)))) := ⟨_, rfl⟩
  rw [← hY] at top
  have rin_100 : t ≤ Y := hY ▸ le_max_left _ _
  have pol_105 := h.adjoint_relation_of_comparison.trans_le rin_100
  obtain ⟨y, hy⟩ : ∃ y : K, (C.S x0).wei_121 (ι y) = Y := by
    rcases max_choice t ((C.S x0).wei_121 (NondegenerateAdjointRepresentation E u θ η ((C.S x0).δ (d0 x0)))) with c | c <;> rw [hY, c]
    exacts [⟨2, by rw [map_ofNat, h.two]⟩, ((C.S x0).scale _).imp fun _ z => z.symm]
  have h_loc_11384 : sum_109 Y = 0 := by rw [← hy, (C.S x0).sum_compl_eq_zero_1]
  have h_loc_7866 : sum_109 (Y ^ 4) = 0 := by rw [← hy, ← map_pow, (C.S x0).sum_compl_eq_zero_1]
  have la : ∀ x, TranslatedFrame u (C.S x) → ∀ d m,
      (C.S x).wei_121 (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) - NondegenerateAdjointRepresentation E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).wei_121 (distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) - NondegenerateAdjointRepresentation E u θ η ((C.S x).δ (d0 x))) < Y ∧
      (C.S x).wei_121 (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d)) ≤ Y ∧ (C.S x).wei_121 (weighted_polynomial_submodule_of_lattice_pairs E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) 1) ≤ Y := fun x a d m => by
    have v := h.level_coordinate_comparison hz a 0
    have evr_100 : (C.S x).wei_121 (NondegenerateAdjointRepresentation E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) - NondegenerateAdjointRepresentation E u θ η ((C.S x).δ d)) < t :=
      (v.pt.adjoint_transform_sub_valuation_le v.hz (directional_weighted_fiber_estimate_1 _ d) m).trans_lt (h.integral_base_of_positive_level x)
    have blm_100 : (C.S x).wei_121 (NondegenerateAdjointRepresentation E u θ η ((C.S x).δ d) - NondegenerateAdjointRepresentation E u θ η ((C.S x).δ (d0 x))) < t :=
      (h.valuation_of_directional_difference hz ((N.bounded_doubled_coordinates a).projective_chart_valuation_estimate 0) v.pt (d0 x) d).2.2.1 rfl
    have def_100 := ((C.S x).wei_121.map_add_lt evr_100 blm_100).trans_le rin_100
    rw [sub_add_sub_cancel] at def_100
    have par_102 := (C.S x).wei_121.map_add_le def_100.le ((le_max_right _ _).trans (top x a))
    rw [sub_add_cancel] at par_102
    obtain ⟨auxiliary_height_bound, polynomial_matrix_data_1⟩ := (h.level_coordinate_comparison hz a m).directional_valuation_bounds d ((h.two x).trans_le rin_100) par_102
    have ideal_polynomial_data := (C.S x).wei_121.map_add_lt polynomial_matrix_data_1 def_100
    rw [sub_add_sub_cancel] at ideal_polynomial_data
    exact ⟨def_100, ideal_polynomial_data, par_102, auxiliary_height_bound⟩
  have valuation_algebra_map : ∀ {A : DualDerivationBasis C → Prop} (m : Fin 4), BoundaryClosedFlags C (fun x => TranslatedFrame u (C.S x)) A → (∀ e, A e → AffineRelationSystem u m (W C e)) →
      ∀ e, A e → W C e (weighted_polynomial_submodule_of_lattice_pairs E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) 1) ≤ Y := fun m R o => R.le (fun δ => weighted_polynomial_submodule_of_lattice_pairs E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) δ 1) pol_105.ne' h_loc_11384
    (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun x _ d d' a b => by
      obtain ⟨z, p⟩ := h.field_range_le_of_ratios_generate (o _ a).up
      exact ((h.valuation_of_directional_difference hz (o _ a).up p d d').1.trans rin_100).trans_lt b) (fun e a _ => (la e.1 a e.2 m).2.2.2)
    fun e a => h.fin (o e a) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun R r _ g => r.commute_or_bounded_common_multiple.2.2 g) fun v z n c =>
      c.reg.commute_or_bounded_common_multiple.2.2 (exists_inverse_with_denominator_1 (h.valuation_bound_of_derivation_basis c (by simp [tendsto_coeff_sum_smul]) one_ne_zero order_one_of_is_big_o (h.normalized_minor_values hz (o e a)).1))
  have real_linear_combination := N.translated_frame_opposed_flags.le (fun δ => NondegenerateAdjointRepresentation E (derivation_bound_of_galois 0 u) (derivation_bound_of_galois 0 θ) (derivation_bound_of_galois 0 η) δ) pol_105.ne' h_loc_11384 (fun e => h.mem_term_of_equivariance e 0 (by simp [tendsto_coeff_sum_smul]))
    (fun x _ d d' a b => (((h.valuation_of_directional_difference hz (a.projective_chart_valuation_estimate 0).up (h.derivation_tower_empty_tail (fun i => differential_dehomogenization _ d (a i)) 0) d d').2.2.1 rfl).trans_le rin_100).trans b)
    (fun e a _ => (la e.1 a e.2 0).2.2.1) fun e a => h.fin (a.projective_chart_valuation_estimate 0) (h.mem_term_of_equivariance e 0 (by simp [tendsto_coeff_sum_smul]))
      (fun R r g _ => (r.exists_embedding_transcendental_image g).2.2.2.1) fun v z n c => (c.reg.exists_embedding_transcendental_image (h.inverse_coordinate_mem_valuation_subring c a)).2.2.2.1
  have weierstrass_coordinate_data : ∀ m x, ¬ TranslatedFrame u (C.S x) → ∀ d d', WeightedIrreducibilityBounds u m (W C ⟨x, d⟩) →
      Y ^ 4 ≤ (C.S x).wei_121 (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) ^ 4) → (C.S x).wei_121 (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d') ^ 4 -
        bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) ^ 4) < (C.S x).wei_121 (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) ((C.S x).δ d) ^ 4) := fun m x _ d d' a b => by
    obtain ⟨z, p⟩ := h.field_range_le_of_ratios_generate (N.not_countable_image_ball _ m a).up
    exact valuation_pow_sub_lt _ (((h.valuation_of_directional_difference hz (N.not_countable_image_ball _ m a).up p d d').2.1.trans_le (pow_le_pow_left' rin_100 4)).trans_le b)
  have card_root_scale := fun m => (N.translated_boundary_closed_flags m).le (fun δ => bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) δ ^ 4) (pow_pos pol_105 4).ne' h_loc_7866
    (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun x a d d' b c => weierstrass_coordinate_data m x a d d' b c.le) (fun e a _ => by
      have := (C.S e.1).wei_121.map_add_le (la e.1 a e.2 m).2.1.le ((le_max_right _ _).trans (top _ a))
      rw [sub_add_cancel] at this
      rw [map_mul, (N.bounded_doubled_coordinates a).symmetric_shear_conjugation h.ne, one_mul, map_pow]; exact pow_le_pow_left' this 4)
    fun e a => h.fin (N.not_countable_image_ball e m a) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul]))
      (fun R r g _ => (r.exists_embedding_transcendental_image g).2.2.2.2.1 fun z => by simpa [z] using (h.normalized_minor_values hz (N.not_countable_image_ball e m a)).1)
      fun v z n c => (h.derivation_ratio_integral hz c (N.not_countable_image_ball e m a)).2.1
  obtain ⟨e0, m, s0, com_109⟩ : ∃ (e : DualDerivationBasis C) (m : Fin 4), WeightedIrreducibilityBounds u m (W C e) ∧ W C e (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) ^ 4) = Y ^ 4 := by
    obtain ⟨L, hL⟩ : ∃ L, L = NondegenerateAdjointRepresentation E u θ η ((C.S x0).δ (d0 x0)) * ι y⁻¹ := ⟨_, rfl⟩
    have sc : ∀ (w : Valuation F Γ) x, w (ι y) = Y → w (x * ι y⁻¹) = w x / Y := fun w x a => by
      rw [map_inv₀, ← div_eq_mul_inv, map_div₀, a]
    have coordinate_exponent_2 := fun d => (weight_algebra_map (C.S x0) d y).trans hy
    have L1 : (C.S x0).wei_121 L ≤ 1 := by rw [hL, sc _ _ hy, div_le_one₀ pol_105, hY]; exact le_max_right _ _
    have galois_valuation_estimate : ∀ {X}, (C.S x0).wei_121 (X - NondegenerateAdjointRepresentation E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).wei_121 (X * ι y⁻¹ - L) < 1 :=
      fun a => by rwa [hL, ← sub_mul, sc _ _ hy, div_lt_one₀ pol_105]
    have threshold_subspace_1 := N.bounded_doubled_coordinates embedding_weights_of_nonreal_conjugates
    have h_loc_10033 : ∀ j, (C.S x0).wei_121 (bilinear_mem_span_of_mem_span u j) = 1 := (valuation_comparison_of_transcendental (h.derivation_tower_empty_tail threshold_subspace_1 0)).1
    have val : ∀ d m {X}, AffineRelationSystem u m ((C.S x0).w d) → (C.S x0).wei_121 L = 1 →
        (C.S x0).wei_121 (X - NondegenerateAdjointRepresentation E u θ η ((C.S x0).δ (d0 x0))) < Y → (C.S x0).w d (bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4) =
          (C.S x0).w d (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * X ^ 4) / Y ^ 4 * (C.S x0).w d (bilinear_mem_span_of_mem_span u (derivation_bound_of_galois m id 3)) ^ 4 := fun d m X a b c => by
      rw [bilinear_derivation_bound h.ne m, map_mul, map_mul, map_mul, map_mul, map_mul, a.pow_ratio_bounds_of_mul_eq h.ne (i := 1) (by decide),
        a.pow_ratio_bounds_of_mul_eq h.ne (i := 2) (by decide), map_pow, map_pow, map_pow, ← mab_100 _ d ((galois_valuation_estimate c).trans_eq b.symm), sc _ _ (coordinate_exponent_2 d),
        mul_one, mul_one, div_pow, mul_right_comm, mul_div_assoc]
    have cont_diff_at_smul_fderiv_apply : (C.S x0).wei_121 L < 1 → (C.S x0).wei_121 (bilinear_mem_span_of_mem_span u 0 * bilinear_mem_span_of_mem_span u 1 * bilinear_mem_span_of_mem_span u 2 * L ^ 4) < 1 := fun a => by
      rw [map_mul, map_mul, map_mul, h_loc_10033, h_loc_10033, h_loc_10033, map_pow, one_mul, one_mul, one_mul]
      exact pow_lt_one₀ zero_le' a four_ne_zero
    have v : WittLiftValuationData E (C.S x0) u θ η (C.q x0) := h.level_coordinate_comparison hz embedding_weights_of_nonreal_conjugates 0
    obtain ⟨d, i, evr_100, blm_100, def_100⟩ := v.exit ((C.empty_set_condition x0).imp fun _ a => ⟨a.1, a.2.1, fun g symmetric_shear_conjugation b d =>
        ⟨(a.2.2 g symmetric_shear_conjugation b d).1, (a.2.2 g symmetric_shear_conjugation b d).2.1, fun z => z.elim⟩⟩) (y := y⁻¹) (L := L)
      (show (C.S x0).wei_121 _ ≤ 1 by rwa [sc _ _ hy, div_le_one₀ pol_105, h.two]) L1
      (by
        rw [hL, sc _ _ hy, sc _ _ hy, div_eq_one_iff_eq pol_105.ne', div_eq_one_iff_eq pol_105.ne', h.two, hY]
        exact (max_choice _ _).imp Eq.symm Eq.symm)
      (fun d => galois_valuation_estimate (la x0 embedding_weights_of_nonreal_conjugates d 0).1) (fun d a => by
        have a' : ∀ i, (C.S x0).w d (u i) = (C.S x0).w d (u 3) := fun i => by
          have := a i
          rwa [bilinear_mem_span_of_mem_span, map_div₀, Valuation.map_neg, div_eq_one_iff_eq (valuation_pos_of_ne_zero _ (h.ne 3)).ne'] at this
        have un : PeriodIsogenyData u (W C ⟨x0, d⟩) := fun i => valuation_max_four_eq.2 fun j => ((a' j).trans (a' i).symm).le
        refine ⟨L1.lt_or_eq.elim (fun c => (directional_lt_of_order_zero _ d order_one_of_is_big_o c).le) fun c => ?_, ?_⟩
        · rw [← mab_100 _ d ((galois_valuation_estimate (la x0 embedding_weights_of_nonreal_conjugates d 0).1).trans_eq c.symm), sc _ _ (coordinate_exponent_2 d), div_le_one₀ pol_105]; exact real_linear_combination _ un
        · rw [sc _ _ (coordinate_exponent_2 d), div_le_one₀ pol_105]; exact valuation_algebra_map 0 N.translated_frame_opposed_flags (fun _ z => z.projective_chart_valuation_estimate 0) _ un)
      fun d => by
        rcases L1.lt_or_eq with c | c
        · exact ⟨3, by
            rw [← map_pow]; exact (DirectionalValuationData.dir_102 _ d ((cont_diff_at_smul_fderiv_apply c).trans_eq (by rw [map_pow, h_loc_10033, one_pow]))).le⟩
        rcases isogeny_or_irreducibility ((C.S x0).w d) u with a | ⟨m, a⟩
        · refine ⟨_, (val d 0 (a.projective_chart_valuation_estimate 0) c (la x0 embedding_weights_of_nonreal_conjugates d 0).1).trans_le (mul_le_of_le_one_left' ?_)⟩
          rw [div_le_one₀ (pow_pos pol_105 4), map_mul, a.symmetric_shear_conjugation h.ne, one_mul, map_pow]
          exact pow_le_pow_left' (real_linear_combination ⟨x0, d⟩ a) 4
        · exact ⟨_, (val d m (N.not_countable_image_ball ⟨x0, d⟩ m a) c (la x0 embedding_weights_of_nonreal_conjugates d m).2.1).trans_le
            (mul_le_of_le_one_left' ((div_le_one₀ (pow_pos pol_105 4)).2 (card_root_scale m ⟨x0, d⟩ a)))⟩
    rw [bilinear_mem_span_of_mem_span, map_div₀, Valuation.map_neg, div_lt_one₀ (valuation_pos_of_ne_zero _ (h.ne 3))] at evr_100
    have a : WeightedIrreducibilityBounds u i (W C ⟨x0, d⟩) := evr_100.trans_le (valuation_le_coordinate_bound _ _ _)
    rw [val d i (N.not_countable_image_ball _ i a) (L1.lt_or_eq.resolve_left fun c => def_100.not_gt (directional_lt_of_order_zero _ d order_one_of_is_big_o (cont_diff_at_smul_fderiv_apply c)))
      (la x0 embedding_weights_of_nonreal_conjugates d i).2.1] at def_100
    exact ⟨⟨x0, d⟩, i, a, le_antisymm (card_root_scale i _ a) ((one_le_div₀ (pow_pos pol_105 4)).1
      (def_100.trans (mul_le_of_le_one_right' (pow_le_one' (blm_100 _) 4))))⟩
  have R := (N.translated_boundary_closed_flags m).top (fun δ => bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) δ ^ 4) h_loc_7866 (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (weierstrass_coordinate_data m) (card_root_scale m)
  have h_ne_zero_678 : ∀ {e v z n}, DerivationPlaceConditions E u θ η C m e v z n → WeightedIrreducibilityBounds u m (W C e) ∧ W C e (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * distinguished_element E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) ^ 4) = Y ^ 4 →
      n = 0 ∨ n = 8 := fun c a => (Classical.em _).imp_right fun n0 => (h.derivation_ratio_integral hz c (N.not_countable_image_ball _ m a.1)).2.2 n0
    (h.valuation_bound_of_derivation_basis c (by simp [tendsto_coeff_sum_smul]) (pow_pos pol_105 4).ne' h_loc_7866 a.2)
  have symmetric_shear_conjugation : ∀ e, WeightedIrreducibilityBounds u m (W C e) → W C e (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) < 1 := fun e a => ((N.not_countable_image_ball e m a).symmetric_shear_conjugation h.ne).2.2 a
  have h_loc_4849 := R.weight_lt_of_boundary_bound (fun _ => bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 0 3 ^ 8) one_ne_zero order_one_of_is_big_o (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul]))
    (fun _ _ _ _ _ a => sta_101 (zero_lt_one.trans_le a)) (fun e a b => by
      rw [map_mul, map_pow, h.coordinate_weight_eq_one e (by decide) ((valuation_comparison_of_transcendental (h.derivation_tower_empty_tail (N.bounded_doubled_coordinates a) m)).2 0 (by decide)).1, one_pow, mul_one]
      exact symmetric_shear_conjugation e b.1)
    fun e a => h.fin (N.not_countable_image_ball e m a.1) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun R r g _ => (r.exists_embedding_transcendental_image g).2.2.2.2.2.1) fun v z n c => by
      simpa [c.reg.toIsHypersurfacePresentation.exists_commuting_adjoint_operator] using valuation_log_deriv_power_le_one c.pl c.ht c.reg.deriv_adjoint_exponential (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm (one_mem _) (zero_mem _)
        ((h_ne_zero_678 c a).imp_right Eq.ge)
  have h_loc_3649 := R.weight_lt_of_boundary_bound (fun δ => bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * mutual_dependence_and_separation_1 E (derivation_bound_of_galois m u) δ ^ 8) (pow_pos h.adjoint_relation_of_comparison 8).ne' (h.tod 8) (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul]))
    (fun x nb d d' a b => by
      have o := (N.not_countable_image_ball _ m a.1).up
      obtain ⟨z, p⟩ := h.field_range_le_of_ratios_generate o
      refine valuation_pow_sub_lt _ (lt_of_lt_of_le ?_ b)
      rw [map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (h.valuation_of_directional_difference hz o p d d').2.2.2 8)).trans_lt ?_
      rw [mul_pow, mul_left_comm]
      refine mul_lt_of_lt_one_right (pow_pos h.adjoint_relation_of_comparison 8) ?_
      rcases max_choice 1 ((C.S x).wei_121 (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 0 3)) with c | c <;> rw [c]
      · rw [one_pow, mul_one]; exact (o.symmetric_shear_conjugation h.ne).2.2 (N.weighted_irreducibility_bounds_1 nb a.1)
      · rw [← map_pow, ← map_mul]; exact weight_lt_of_forall_direction_lt _ d order_one_of_is_big_o fun d' => h_loc_4849 ⟨x, d'⟩ (R.inner x nb d d' a))
    (fun e a b => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left' (((h.level_coordinate_comparison hz a m).sec_103 e.2).trans_eq (h.exists_ring_maps_with_nilpotent_images e)) 8)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos h.adjoint_relation_of_comparison 8) (symmetric_shear_conjugation e b.1)))
    fun e a => h.fin (N.not_countable_image_ball e m a.1) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun R r g _ => (r.exists_embedding_transcendental_image g).2.2.2.2.2.2) fun v z n c => by
      have := valuation_log_deriv_power_le_one c.pl c.ht c.reg.deriv_adjoint_exponential (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm (neg_mem (c.reg.all 1 (by decide)).2.2.2)
        (mul_mem (h.derivation_ratio_integral hz c (N.not_countable_image_ball e m a.1)).1 (c.reg.all 1 (by decide)).1) ((h_ne_zero_678 c a).imp_right Eq.ge)
      rw [c.reg.toIsHypersurfacePresentation.exists_commuting_adjoint_operator] at this
      exact (congrArg v (by rw [mutual_dependence_and_separation_1]; ring)).trans_le this
  have t1 := fun e => h.tm e m 1 (by simp [tendsto_coeff_sum_smul]) (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) (by simp [tendsto_coeff_sum_smul])
  have fin := R.le (fun _ => 1 / bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) one_ne_zero order_one_of_is_big_o t1 (fun _ _ _ _ _ => sta_101)
    (fun e a _ => by rw [map_div₀, (N.bounded_doubled_coordinates a).symmetric_shear_conjugation h.ne, map_one, div_one])
    (fun e a => h.fin (N.not_countable_image_ball e m a.1) (t1 e) (fun R _ g _ => by rw [one_div]; exact g.2) fun v z n c => by
      have o := N.not_countable_image_ball e m a.1
      rcases h_ne_zero_678 c a with rfl | rfl
      · rw [map_div₀, valuation_linear_fraction_eq_one c.pl (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm, map_one, div_one]
      refine ((valuation_specialization c.pl c.ht c.reg c.hd c.hm (fun x hx y hy b => ?_)
        (h.valuation_bound_of_derivation_basis c (by simp [tendsto_coeff_sum_smul]) one_ne_zero order_one_of_is_big_o (h.normalized_minor_values hz o).1) (h.valuation_bound_of_derivation_basis c (by simp [tendsto_coeff_sum_smul]) one_ne_zero order_one_of_is_big_o (h.normalized_minor_values hz o).2)
        (h.valuation_bound_of_derivation_basis c (by simp [tendsto_coeff_sum_smul]) (pow_pos pol_105 4).ne' h_loc_7866 a.2) ((h.exists_ring_maps_with_nilpotent_images e).trans_lt h.affine_height_le_of_pullback_vanishes) (h.normalized_minor_values hz o).1 (h.normalized_minor_values hz o).2
        ((h.exists_ring_maps_with_nilpotent_images e).trans_le rin_100) ?_ (valuation_algebra_map m (N.translated_boundary_closed_flags m) (fun e => N.not_countable_image_ball e m) e a.1) (by rw [h.exists_ring_maps_with_nilpotent_images]; exact h_loc_3649 e a)).ne a.2).elim
      · rcases eq_or_ne y 0 with rfl | frame_residual
        · rw [map_zero] at b ⊢; exact valuation_pos_of_ne_zero _ (v.ne_zero_iff.1 b.ne')
        · refine lt_of_not_ge fun k => b.not_ge ?_
          have := (c.tm _ (h.tm e m x hx y hy)).2 (by rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero _ frame_residual)])
          rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero _ frame_residual)] at this
      · have := hw e m a.1
        rw [map_mul, mixed_monomial_reconstruction, map_div₀, map_mul, map_pow, o.pow_ratio_bounds_of_mul_eq h.ne (i := 1) (by decide), o.pow_ratio_bounds_of_mul_eq h.ne (i := 2) (by decide),
          mul_one, one_pow, div_one, ← map_mul] at this
        rwa [h.exists_ring_maps_with_nilpotent_images]) e0 ⟨s0, com_109⟩
  rw [map_div₀, map_one, div_le_one₀ (valuation_pos_of_ne_zero _ ((h.dt.derivation_bound_of_galois m).symmetric_shear_conjugation 0))] at fin
  exact fin.not_gt (symmetric_shear_conjugation e0 s0)
omit hz in
theorem exists_complementary_rational_matrices {e : DualDerivationBasis C} {v : Valuation F Γ} (b : directional_valuation_condition_1 (C.S e.1) (C.q e.1 e.2) (IsTerm C e) e.2 v) (i : Fin 4) :
    valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ valuation_pow_degree_le_of_total_degree_le v u i = 8 := by
  by_cases a : WeightedIrreducibilityBounds u i (W C e)
  · obtain ⟨z, n, c⟩ := h.exists_valuation_witnesses (h.not_countable_image_ball e i a) b
    have := h.weighted_and_affine_bounds.resolve_left (fun k => h.absolute_value_bound_of_fg k.2 k.1) e i a v z n c
    rw [c.ord]; omega
  · left
    rw [valuation_pow_degree_le_of_total_degree_le, maximizer_of_ratio_comparison h.ne (fun i j => (b.2.2.2.2 _ (h.definable_coordinate_bounds e i j)).2) (le_antisymm (valuation_le_coordinate_bound _ _ _) (not_lt.1 a)), sub_self]
end ScaledDerivationConditions

end w_arith.distance_configuration_condition
