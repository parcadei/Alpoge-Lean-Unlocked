import P.WeightedIrreducibilityBounds_M40208

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : RootedValuationFamily D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure ScaledDerivationConditions : Prop extends UnitRatioConditions u C where
  dt : IsHypersurfacePresentation E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  exists_bounded_normalizing_exponent : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ intertwining_condition E (derivation_bound_of_galois m u) ∈ B
  matrix_reduction_of_auxiliary_bounds : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ tendsto_coeff_sum_smul E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e), ∀ y ∈ tendsto_coeff_sum_smul E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e), x / y ∈ IsTerm C e
  two : ∀ x, (C.S x).wei_121 2 = t
  exists_period_isogeny_data : ∀ x i j, i ≠ j → (C.S x).wei_121 (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u → (C.S x).wei_121 (u j) = n746359 (C.S x).wei_121 u →
    (C.S x).wei_121 (zero_free_polydisc_iff_ring_bifiltration E u θ i j) ≤ (C.S x).wei_121 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).wei_121.valuationSubring
  hH : ∀ x, PeriodIsogenyData u (C.S x).wei_121 → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).wei_121 (gram_form_eq_quadratic_of_sum E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure DerivationPlaceConditions (e : DualDerivationBasis C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : Place_1 K v
  ht : sum_109 (v z) = 1
  reg : EquivariantDomainMap E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) v.valuationSubring
  hd : ∀ g, v (det_linear_evaluations_eq_det_mul_det C e g) ≤ v g
  hm : sum_109 (v (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ IsTerm C e, sum_109 (W C e g) = sum_109 (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : AffineRelationSystem u m v
  ord : valuation_pow_degree_le_of_total_degree_le v u m = n
namespace ScaledDerivationConditions
variable (h : ScaledDerivationConditions E u θ η C t)
include h
theorem mem_term_of_equivariance (e : DualDerivationBasis C) (m : Fin 4) {x : F} (hx : x ∈ tendsto_coeff_sum_smul E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e)) : x ∈ IsTerm C e := by
  simpa using h.tm e m x hx 1 (by simp [tendsto_coeff_sum_smul])
theorem block_mem_lie_algebra_iff {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : derivation_bound_of_galois m θ i ∈ O ∧ derivation_bound_of_galois m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.matrix_reduction_of_auxiliary_bounds (derivation_bound_of_galois m id i)
  rw [reindex_apply_2 θ, reindex_apply_2 η, e, e']
  exact ⟨a c, a c'⟩
theorem exists_valuation_witnesses {e : DualDerivationBasis C} (a : AffineRelationSystem u m (W C e)) {v : Valuation F Γ} (b : directional_valuation_condition_1 (C.S e.1) (C.q e.1 e.2) (IsTerm C e) e.2 v) :
    ∃ z n, DerivationPlaceConditions E u θ η C m e v z n := by
  obtain ⟨evr_100, ⟨z, blm_100⟩, def_100, par_102, auxiliary_height_bound⟩ := b
  have ok : AffineRelationSystem u m v := fun i hi => maximizer_of_ratio_comparison h.ne (fun i j => (auxiliary_height_bound _ (h.definable_coordinate_bounds e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_nonneg evr_100).1 (ok.symmetric_shear_conjugation h.ne).1)
  have o : valuation_pow_degree_le_of_total_degree_le v u m = n := by
    rw [← hn, LevelSeven_1.valuation_pow_degree_le_of_total_degree_le, ← ok _ (permuted_index_ne_base (i := 3) (by decide)), ← sum_compl_coordinates_map_div (h.ne _) (h.ne _), ok.bilinear_mem_span_of_mem_span, identity_index_at_zero, map_div₀,
      ok _ (permuted_index_ne_base (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, evr_100, blm_100, ⟨h.dt.derivation_bound_of_galois m, fun g hg => ?_, fun g hg => (par_102 g).1.trans hg,
    fun i hi => ⟨(ok.pow_ratio_bounds_of_mul_eq h.ne hi).le, exists_inverse_with_denominator_1 (ok.pow_ratio_bounds_of_mul_eq h.ne hi)⟩, h.block_mem_lie_algebra_iff (algebra_map_mem_valuation_subring evr_100) m, by simpa using inv_nat_cast_mem_valuation_subring evr_100 7⟩,
    fun g => (par_102 g).1, hn, ?_, auxiliary_height_bound, ok, o⟩
  · rw [hc]; exact smul_derivation_mem_valuation_subring evr_100 def_100 c g hg
  · have := h.exists_bounded_normalizing_exponent v evr_100 ⟨z, blm_100⟩ m
    rw [o] at this
    omega
theorem fin {e : DualDerivationBasis C} (a : AffineRelationSystem u m (W C e)) {f : F} (hf : f ∈ IsTerm C e)
    (hR : ∀ R : Subalgebra K F, EquivariantDomainMap E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (det_linear_evaluations_eq_det_mul_det C e) R → bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 ∈ R ∧ (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0)⁻¹ ∈ R → (intertwining_condition E (derivation_bound_of_galois m u))⁻¹ ∈ R → f ∈ R)
    (wed_100 : ∀ v z n, DerivationPlaceConditions E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) i ∈ R ∧ (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) i)⁻¹ ∈ R := fun i => by
      rw [bilinear_mem_span_of_mem_span, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, reindex_apply_2 u m i, reindex_apply_2 u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.derivation_bound_of_galois m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.block_mem_lie_algebra_iff R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.exists_valuation_witnesses a b
    rw [(c.tm f hf).1]; exact (valuation_le_one_iff_nonneg c.pl).1 (wed_100 v z n c)
theorem sum_vanishes_iff_on_uniqueness_sets (x : C.V) (n : ℕ) : (C.S x).wei_121 (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : sum_109 (t ^ n) = 0 := by rw [← h.sum_vanishes_iff_on_uniqueness_sets C.root, (C.S _).sum_compl_eq_zero_1]
theorem affine_height_le_of_pullback_vanishes : t < 1 := (h.two C.root).symm.trans_lt ValueGroupArithmetic.ae_smul_norm_le_of_kernel_ne_zero
theorem exists_ring_maps_with_nilpotent_images (e : DualDerivationBasis C) : W C e 2 = t := by
  have := weight_algebra_map _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem exists_integral_regular_representation {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) {i : Fin 4} (hi : i ≠ 0) : (C.S x).wei_121 (zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) i 3) ≤ (C.S x).wei_121 2 := by
  rw [linear_action_coordinate_identity]; exact h.pp x _ _ (a _ (permuted_index_ne_base hi)) (a _ (permuted_index_ne_base (by decide)))
theorem witt_coordinate_lift_of_bound {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) {y : F} (e : (C.S x).wei_121 (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) = (C.S x).wei_121 (y ^ 28))
    (b : (C.S x).wei_121 (y ^ 4 * gaussian_twist_jet E (derivation_bound_of_galois m u)) ≤ (C.S x).wei_121 2) : WittCoordinateLift E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.S x).wei_121 y :=
  ⟨h.dt.derivation_bound_of_galois m, ValueGroupArithmetic.ae_smul_norm_le_of_kernel_ne_zero, (pow_le_one_iff_of_nonneg (a := (C.S x).wei_121 y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.symmetric_shear_conjugation h.ne).1), e, a.pow_ratio_bounds_of_mul_eq h.ne (by decide), a.pow_ratio_bounds_of_mul_eq h.ne (by decide),
    fun i j c => by rw [reindex_apply_2 θ m i, reindex_apply_2 θ m j]; exact h.exists_period_isogeny_data x _ _ (derivation_coordinates_pairwise_distinct m i j c), h.exists_integral_regular_representation a (by decide),
    h.exists_integral_regular_representation a (by decide), b⟩
theorem derivation_tower_empty_tail {x : C.V} (a : PeriodIsogenyData u (C.S x).wei_121) (m : Fin 4) : WittCoordinateLift E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.S x).wei_121 1 :=
  h.witt_coordinate_lift_of_bound (a.projective_chart_valuation_estimate m) (by rw [a.symmetric_shear_conjugation h.ne, one_pow, map_one]) (by
    have b : (C.S x).wei_121 (zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) 0 3) ≤ (C.S x).wei_121 2 := by rw [linear_action_coordinate_identity]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).wei_121 (by linear_combination -(h.dt.derivation_bound_of_galois m).translated_term_eq_add_sub)).trans_le ((C.S x).wei_121.map_add_le
      ((C.S x).wei_121.map_sub_le b (h.exists_integral_regular_representation (a.projective_chart_valuation_estimate m) (i := 1) (by decide))) (h.exists_integral_regular_representation (a.projective_chart_valuation_estimate m) (i := 2) (by decide))))
theorem coordinate_weight_eq_one (e : DualDerivationBasis C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).wei_121 (zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) i j) ≤ (C.S e.1).wei_121 2) :
    W C e (mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) i j) = 1 := by
  have b := h.exists_period_isogeny_data e.1 _ _ (derivation_coordinates_pairwise_distinct m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.matrix_reduction_of_auxiliary_bounds (derivation_bound_of_galois m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.matrix_reduction_of_auxiliary_bounds (derivation_bound_of_galois m id j)
  rw [zero_free_polydisc_iff_ring_bifiltration, reindex_apply_2 θ m i, reindex_apply_2 θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (mab_100 _ e.2 ((a.trans_lt ValueGroupArithmetic.ae_smul_norm_le_of_kernel_ne_zero).trans_eq b.symm)).trans ((weight_algebra_map _ _ _).trans b)
variable [CharZero F]
theorem adjoint_relation_of_comparison : 0 < t := (valuation_pos_of_ne_zero (C.S C.root).wei_121 two_ne_zero).trans_eq (h.two _)
theorem field_range_le_of_ratios_generate [IsAlgClosed K] {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) : ∃ y, WittCoordinateLift E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) (derivation_bound_of_galois m η) (C.S x).wei_121 y := by
  rcases UnitRatioConditions.weighted_irreducibility_cases a with b | b
  · exact ⟨1, h.derivation_tower_empty_tail b m⟩
  obtain ⟨d⟩ := h.toUnitRatioConditions.differentiable_on_fderiv_apply x
  have k := mem_102 _ d (h.tod 7) ((h.toUnitRatioConditions.translated_boundary_closed_flags m).le (fun _ => bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * gaussian_twist_jet E (derivation_bound_of_galois m u) ^ 7) (pow_pos h.adjoint_relation_of_comparison 7).ne' (h.tod 7)
    (fun e => h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun _ _ _ _ _ => sta_101) (fun e c _ => by
      have c' := h.toUnitRatioConditions.bounded_doubled_coordinates c
      rw [map_mul, c'.symmetric_shear_conjugation h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.derivation_tower_empty_tail c' m).function_subring_on) 7)
    (fun e c => h.fin (h.not_countable_image_ball e m c) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun R r g _ => (r.exists_embedding_transcendental_image g).1) fun v z n c => by
      have := valuation_log_deriv_power_le_one c.pl c.ht c.reg.deriv_adjoint_exponential (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.toIsHypersurfacePresentation.exists_commuting_adjoint_operator] at this
      exact (congrArg v (by rw [gaussian_twist_jet]; ring)).trans_le this) ⟨x, d⟩ (b.exi_145 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.witt_coordinate_lift_of_bound a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).wei_121 (by ring)).trans_le k
omit h in
theorem mixed_monomial_valuation_bound {e : DualDerivationBasis C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : DerivationPlaceConditions E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, evr_100, b', blm_100, e1⟩ := c.reg.local_parameter
  have := lead (X := hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ)) c.pl c.ht c.reg.deriv_adjoint_exponential (c.reg.toIsHypersurfacePresentation.symmetric_shear_conjugation 0) c.hm (c.reg.all 1 (by decide)).1 evr_100 blm_100
    (by rwa [c.reg.toIsHypersurfacePresentation.exists_commuting_adjoint_operator]) c.or
  rw [map_mul, mixed_monomial_reconstruction, map_div₀, map_mul, map_pow, c.ok.pow_ratio_bounds_of_mul_eq hu (i := 1) (by decide), c.ok.pow_ratio_bounds_of_mul_eq hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem inverse_coordinate_mem_valuation_subring {e : DualDerivationBasis C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : DerivationPlaceConditions E u θ η C m e v z n) (a : PeriodIsogenyData u (W C e)) :
    bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 ∈ v.valuationSubring ∧ (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := PeriodIsogenyData.symmetric_shear_conjugation (w := v) (fun i => maximizer_of_ratio_comparison h.ne (fun i j => (c.tm _ (h.definable_coordinate_bounds e i j)).2) (a i)) h.ne m
  ⟨b.le, exists_inverse_with_denominator_1 b⟩
theorem weighted_and_affine_bounds : ((∀ e m, WeightedIrreducibilityBounds u m (W C e) → W C e (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, AffineRelationSystem u m (C.S x).wei_121 → (C.S x).wei_121 (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, WeightedIrreducibilityBounds u m (W C e) → ∀ v z n, DerivationPlaceConditions E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.toUnitRatioConditions.local_sq_error_cutoff_estimate (fun m => mixed_monomial_reconstruction (derivation_bound_of_galois m u) * hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) ^ 4) (mixed_monomial_reconstruction (derivation_bound_of_galois 0 u) * valuation_scalar E (derivation_bound_of_galois 0 u) ^ 4) (pow_pos h.adjoint_relation_of_comparison 12).ne' (h.tod 12)
    (fun e m => ⟨h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul]), h.mem_term_of_equivariance e 0 (by simp [tendsto_coeff_sum_smul])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.not_countable_image_ball e m c) (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul])) (fun R r g _ => (r.exists_embedding_transcendental_image g).2.2.1)
      fun v z n c => (mixed_monomial_valuation_bound c h.ne).1)
    fun e c => h.fin (c.projective_chart_valuation_estimate 0) (h.mem_term_of_equivariance e 0 (by simp [tendsto_coeff_sum_smul])) (fun R r g _ => (r.exists_embedding_transcendental_image g).2.1)
      fun v z n k => (k.reg.exists_embedding_transcendental_image (h.inverse_coordinate_mem_valuation_subring k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.derivation_tower_empty_tail a m
    obtain ⟨s, hs, eval_sum_smul_basis⟩ := dvd_of_common_eval_zero p.ad_sq_sub_two_i_smul_ad_eq_zero
    have := p.inv_seven_mem_valuation_subring; have := exists_inverse_with_denominator_1 p.g2
    have : mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3 ∈ (C.S x).wei_121.valuationSubring := p.determinant_equations_of_local_bounds.le
    have : bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 ∈ (C.S x).wei_121.valuationSubring := (a.symmetric_shear_conjugation h.ne m).le
    have : bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 1 ∈ (C.S x).wei_121.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at eval_sum_smul_basis
    have k : (C.S x).wei_121 (mixed_monomial_reconstruction (derivation_bound_of_galois m u) * (hypersurface_coefficient_family E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) - valuation_scalar E (derivation_bound_of_galois m u)) ^ 4) ≤ t ^ 12 := (valuation_subring_le_of_center_le
      (r := bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0 * bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 1 * (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * mul_vec_mem_valuation_ring E (derivation_bound_of_galois m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [hypersurface_coefficient_family, eval_sum_smul_basis, mixed_monomial_reconstruction]; ring)).trans_eq (h.sum_vanishes_iff_on_uniqueness_sets x 12)
    rw [h.dt.mixed_monomial_transform 0, ← h.dt.mixed_monomial_transform m] at b ⊢
    refine valuation_pow_sub_lt _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).wei_121.map_eq_of_sub_lt (valuation_pow_sub_lt _ ?_)).symm) id))
    exact ((congrArg (C.S x).wei_121 (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (mixed_monomial_valuation_bound c h.ne).2 n0
      (valuation_linear_fraction_eq_one c.pl (a e m b).1 ((c.tm _ (h.mem_term_of_equivariance e m (by simp [tendsto_coeff_sum_smul]))).1.symm.trans (a e m b).2))
end ScaledDerivationConditions

end w_arith.distance_configuration_condition
