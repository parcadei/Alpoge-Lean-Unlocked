import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSupport_1
open has_bounded_polynomial_representation.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem neg_part_apply_1 {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem mem_local_ring_of_mem_approx {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (h_loc_11616 : φ ∈ U)
    (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ) : x ∈ exists_column_choice_for_det_product W f U :=
  Subring.subset_closure ⟨φ, hφ, h_loc_11616, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem mem_approximation_ring (φ : L) : φ ∈ preserves_product_and_polynomial_of_approx W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, coordinate_mem_generated_field rfl⟩

theorem algebra_map_mem_approximation (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ preserves_product_and_polynomial_of_approx W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, algebra_map_mem_gen_1 ha⟩

theorem mem_local_subring {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ exists_column_choice_for_det_product W f U :=
  mem_local_ring_of_mem_approx (Set.mem_insert _ _) hfU (mem_approximation_ring f)

theorem bounded_constant_belongs_to_localization (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ exists_column_choice_for_det_product W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact mem_local_ring_of_mem_approx (Set.mem_insert _ _) h (algebra_map_mem_approximation f ha)
  · exact mem_local_ring_of_mem_approx (Set.mem_insert_of_mem _ rfl) h (algebra_map_mem_approximation _ ha)

theorem residue_zpow_1 (V : ValuationExtensionWithFrame L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.dist_le_of_rare_residue_error (x ^ n) = V.dist_le_of_rare_residue_error x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.reduction_pow hm n
  · rw [zpow_negSucc, zpow_negSucc, V.red_inv_of_valuation_one (by rw [map_pow, hx, one_pow]), V.reduction_pow hm]

theorem eval_eq_residue_of_close (b : PolynomialIdentityWitness L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.dist_le_of_rare_residue_error (y - algebraMap K L a)) < 1) : b.2.ev (b.1.dist_le_of_rare_residue_error y) = residue W ⟨a, ha⟩ := by
  apply PadicComplexValuation.eval_eq_quadratic_remainder
  rwa [b.1.red_sub hy ((b.1.above a).2 ha),
    show b.1.dist_le_of_rare_residue_error (algebraMap K L a) = _ from b.1.map_algebra_map_eq_algebra_map_residue ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : ConnectedPolynomialTests)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem frame_coeff_ne_zero_of_not_translated (c : ResidueDerivationData_1 W f) {U : ValuationSubring L} (hU : UniformSectionFrameBounds W U) (hm : ¬ TranslatedFrame K U f) :
    c.t (exists_column_choice_for_det_product W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.uniform_test_bound K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem local_integrality_bound (c : ResidueDerivationData_1 W f) {x : L} (hx : x ∈ galois_double_theta_translate c.D) (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : UniformSectionFrameBounds W U) (hm : ¬ TranslatedFrame K U f) : x / c.t (exists_column_choice_for_det_product W f U) ∈ exists_column_choice_for_det_product W f U := by
  have ht := frame_coeff_ne_zero_of_not_translated h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (exists_column_choice_for_det_product W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.tangent_finrank_eq_trdeg_of_adjoin_eq_top Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (mem_divisor_space_iff_2 x0).1 hx Q
    rw [← PadicComplexValuation.valuation_exponent_nonneg, div_eq_mul_inv, PadicComplexValuation.valuation_exponent_mul _ x0 (inv_ne_zero ht), ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1]
    linarith

include h hW hf in
theorem exists_unit_local_data (c : ResidueDerivationData_1 W f) {x : L} (hx : x ∈ galois_double_theta_translate c.D) (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V)
    (b : PolynomialIdentityWitness L W) (hb : b.1 ∈ exists_bounded_irreducible_cover W f) :
    x / c.t (b.exists_column_choice_for_det_product f) ∈ exists_column_choice_for_det_product W f b.ring ∧ b.1.V.valuation (c.t (b.exists_column_choice_for_det_product f)) = 1 ∧
      b.1.dist_le_of_rare_residue_error (x / c.t (b.exists_column_choice_for_det_product f)) = b.1.dist_le_of_rare_residue_error x / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨local_integrality_bound h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.reduction_div_of_unit (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem residue_derivation_span_bound (c : ResidueDerivationData_1 W f) {x : L} (hx : x ∈ galois_double_theta_translate c.D) (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) :
    c.extension_values_compatible fun V => V.dist_le_of_rare_residue_error x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [mem_divisor_space_iff]
    intro P
    obtain ⟨hy, hu, hr⟩ := exists_unit_local_data h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.integral_valuation_test K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have nonvanishing_on_closed_ball_of_frequently : c.E V P = -P.valuation_pow_degree_le_of_total_degree_le (V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f)) ≠ 0 := V.residue_ne_zero_iff_valuation_eq_one.2 hu
    rw [nonvanishing_on_closed_ball_of_frequently, ← P.valuation_eq_exp_neg_valuation_exponent t0]
    calc P.1 (V.dist_le_of_rare_residue_error x)
        = P.1 (V.dist_le_of_rare_residue_error x / V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f))) * P.1 (V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := exists_unit_local_data h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := exists_unit_local_data h hW hf c hx hV b' hb'
    have hl' : exists_column_choice_for_det_product W f b.ring = exists_column_choice_for_det_product W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have residue_constant_3 := h.integral_valuation_test K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := residue_constant_3.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.exists_column_choice_for_det_product f) - algebraMap K L a ∈ exists_column_choice_for_det_product W f b.ring :=
      Subring.sub_mem _ hy (bounded_constant_belongs_to_localization _ ha)
    have hlt' := ((residue_constant_3.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.exists_column_choice_for_det_product f) ∈ b'.ring := ((residue_constant_3.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [eval_eq_residue_of_close b ((hB.2 _).2.1.1 (residue_constant_3.2.2.1 hy)).1 ha e1.2, eval_eq_residue_of_close b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem residue_value_eq_inverse : ∃ c : ResidueDerivationData_1 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (exists_monic_division_degree_bound K f)⁻ ∧
    ∀ V ∈ exists_bounded_irreducible_cover W f, c.E V = (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻ := by
  have := (h.basic K L W hW).1
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (exists_monic_division_degree_bound K f)⁻, fun V => (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : TranslatedFrame K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [neg_part_apply_1, local_order_eq_valuation_exponent]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.integral_valuation_test K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.valuation_exponent_nonneg f).2 h1
      rw [show Q.valuation_pow_degree_le_of_total_degree_le (1 : L) = 0 by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]]
      omega
    · have : Q.valuation_pow_degree_le_of_total_degree_le f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.valuation_factor_pos_of_finite pair_eq_code_of_equality).1 hc
        exact hfl (mem_local_subring ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.ev_eq_zero_iff_valuation_lt_one hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : TranslatedFrame K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have residue_constant_3 := h.integral_valuation_test K L W hW f hf _ hB.1
    try dsimp only
    rw [neg_part_apply_1, local_order_eq_valuation_exponent]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (residue_constant_3.2.2.1 hfl)).2
      have h2 := (b.2.valuation_exponent_nonneg _).2 h1
      rw [b.1.pow_succ_le_sup, show b.2.valuation_pow_degree_le_of_total_degree_le (1 : b.1.extended_coordinate_values) = 0 by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]]
      omega
    · have : b.2.valuation_pow_degree_le_of_total_degree_le (b.1.dist_le_of_rare_residue_error f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.valuation_factor_pos_of_finite (b.1.residue_ne_zero_iff_valuation_eq_one.2 hu)).1 hc
        exact hfl (mem_local_subring ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem exists_auxiliary_polynomial_1 (c c' : ResidueDerivationData_1 W f) (n : ℤ) : ∃ c'' : ResidueDerivationData_1 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := frame_coeff_ne_zero_of_not_translated h hW hf c hs.1 (hs.2 f).1
    have h_loc_14697 := frame_coeff_ne_zero_of_not_translated h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.tangent_finrank_eq_trdeg_of_adjoin_eq_top Q, c'.tangent_finrank_eq_trdeg_of_adjoin_eq_top Q]
    rw [PadicComplexValuation.valuation_exponent_mul _ t0 (zpow_ne_zero _ h_loc_14697), PadicComplexValuation.valuation_exponent_zpow_1]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have dot_product_singleton_words : c'.t (b.exists_column_choice_for_det_product f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.reduce_prime_pow_mul m1 dot_product_singleton_words, residue_zpow_1 _ hu', PadicComplexValuation.valuation_exponent_mul _ (b.1.residue_ne_zero_iff_valuation_eq_one.2 hu)
      (zpow_ne_zero _ (b.1.residue_ne_zero_iff_valuation_eq_one.2 hu')), PadicComplexValuation.valuation_exponent_zpow_1]
    ring

end ValuationSupport_1

theorem affine_chart_of_connected_tests (h : ConnectedPolynomialTests) : affine_chart_data := by
  unfold affine_chart_data valuation_subring_predicate_condition_2 valuation_subring_predicate_condition_1 field_extension_predicate_condition
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => ValuationSupport_1.frame_coeff_ne_zero_of_not_translated h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => ValuationSupport_1.local_integrality_bound h hW hf c hx hV hU hm, ValuationSupport_1.residue_derivation_span_bound h hW hf c hx hV⟩⟩,
    ValuationSupport_1.residue_value_eq_inverse h hW hf, fun c c' n => ValuationSupport_1.exists_auxiliary_polynomial_1 h hW hf c c' n⟩

end w_arith.UniformTestBounds
