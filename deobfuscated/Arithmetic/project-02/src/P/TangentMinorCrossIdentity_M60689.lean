import P.ExistsChartForParameterFiber_M40967

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtensions
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuationRestriction_5
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem GeneralPosition_1.exists_adjoin_coeffs_of_valuation_cover {d : Derivation K L L} {C : Isr_100 K L} {O : Subring L} {l : L} (g : GeneralPosition_1 ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (e : b.exists_column_choice_for_det_product f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := exists_compatible_residue_derivation hd hb
  exact b.1.residue_ne_zero_iff_valuation_eq_one.1 (g.closed b hb e f δ D).1

theorem GeneralPosition_1.tangent_minor_cross_identity {d : Derivation K L L} {C : Isr_100 K L} {l η : L} {k : ℕ} (g : GeneralPosition_1 ν d C (b.exists_column_choice_for_det_product f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hr : f ∈ b.ring) (hη : relative_derivation_pair_condition W d k (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η) :
    subring_element_condition (b.exists_column_choice_for_det_product f) (η / l ^ k) := by
  have eta_pos : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero eta_pos (pow_ne_zero k g.ne)
  have shifted_commutator_sandwich_eq_zero (b' : PolynomialIdentityWitness L W) (h1 : b'.1 ∈ exists_bounded_irreducible_cover W f) (h2 : b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (shifted_factor_product_ne_zero hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.exists_adjoin_coeffs_of_valuation_cover ν hd h1 h2, one_pow, div_one]
  have mul_106 (P : PadicComplexValuation K L) (e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = b.exists_column_choice_for_det_product f) : P.1 (η / l ^ k) = 1 := by
    rw [P.valuation_eq_exp_neg_valuation_exponent n, ord_div _ eta_pos (pow_ne_zero k g.ne), ← zpow_natCast, P.valuation_exponent_zpow_1, g.tangent_finrank_eq_trdeg_of_adjoin_eq_top P e,
      hη.2 P (valuation_le_one_and_ev_mem ν.tr e (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) hr mem_approximation_ring)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b f)
  exact ⟨n, loc _ (fun b' h1 h2 => valuation_le_iff_inv_mul_mem_comap.1 (shifted_commutator_sandwich_eq_zero b' h1 h2).le) fun P e => (mul_106 P e).le,
    loc _ (fun b' h1 h2 => valuation_le_iff_inv_mul_mem_comap.1 (by rw [map_inv₀, shifted_commutator_sandwich_eq_zero b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, mul_106 P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : SmoothMonicPlaneFrame f z b a G h) {d : Derivation K L L}
include c ν

theorem exi_100 {S : Set L} (hS : S.Finite) : ∃ h', SmoothMonicPlaneFrame f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.exists_column_choice_for_det_product f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.exists_column_choice_for_det_product f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.exists_column_choice_for_det_product f
      · obtain ⟨t, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 shifted_commutator_sandwich_eq_zero, by rw [map_mul, h2, mul_106, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) shifted_commutator_sandwich_eq_zero
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := exists_eval_encoding h1
  have c' : SmoothMonicPlaneFrame f z b a G (p * h) := ⟨c.toSmoothCoordinateFrame, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (coordinate_mem_generated_field (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (coordinate_condition_of_subfield_le le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (aeval_aeval_mem_subring c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.eval_ne_zero_iff_eventually] at this

theorem weighted_finset_estimate (T : ν.IsMeromorphicUnitAtCusp) (hd : d ≠ 0) {w : L} (hw : subring_element_condition (b.exists_column_choice_for_det_product f) w) : ∃ h', SmoothMonicPlaneFrame f z b a G h' ∧
    (exists_chart_for_parameter_fiber ν z b G h').Num_100 W.toSubring Q ∧ subring_element_condition ((exists_chart_for_parameter_fiber ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.sum_abs_log_finite_places_le j ≠ b → x ∈ b.exists_column_choice_for_det_product f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (place_eq_of_coordinate_eq ν c.on (((H.h.uniform_test_bound K L W H.rat f ν.tr b.ring (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := exi_100 ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {deriv_coordinate_ratio G, derivative G, fde_100 G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ analytic_family_algebra W.toSubring) (i : p ∈ ({deriv_coordinate_ratio G, derivative G, fde_100 G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      subring_element_condition (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.polynomial_adjoin_le_gen (generated_pair_le_approximation_ring c.mem (aeval_aeval_mem_subring hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (inv_mem_of_valuation_eq_one_1 ν.tr (uniform_frame_bounds_of_polynomial_identity b) (c.aeval_aeval_mem_generated_ring ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, coordinate_derivative_of_simple_root c.eqn, c.eqn.top,
    fun i j => ⟨mem_family_algebra_iff_coeff.1 c.eqn.mem i j, mem_family_algebra_iff_coeff.1 c'.hmem i j⟩, c'.eval_ne_zero_iff_eventually, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (affine_ratio_bound c.eqn.mem) (.inr (.inr rfl)) (prime_ideal_extension_step ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (derivative_ratio_coeff_mem c.eqn.mem) (.inl rfl) (valuation_coordinate_derivative_eq_one ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((fiber_index_eq_some_iff ν).2 e)
    by_contra! i
    refine h2.not_ge ((gen_mono_of_span_le (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => valuation_algebra_map_le_one_3 _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((sum_smul_div_pow_mem ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (fiber_index_eq_some_iff ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := sub_algebra_map_ev_mem_and_val_lt_one ν T c.exists_fraction_of_adjoin_eq i
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := sub_algebra_map_ev_mem_and_valuation_lt_one ν.tr c.exists_fraction_of_adjoin_eq h1 (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq c.mem)
    refine ⟨unit (derivative_coeff_coeff_mem_subring c.eqn.mem) (.inr (.inl rfl)) (valuation_derivative_eq_one_1 ν c hd n (valuation_exponent_eq_one ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => valuation_le_one_and_ev_mem ν.tr h1 (c'.ring_le_of_generators_mem ν.tr (coordinate_mem_generated_field hy)), ?_⟩
    rw [AnalyticLocalSection.alg_hom_eq_of_separable_pow, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (residue_approximation_of_unit ν c.on n h1 h2 h4 h3 map_zeta_ratio_inv_action determinant_product_equations_of_fintype)

omit c

theorem exists_common_pairing_cone (T : ν.IsMeromorphicUnitAtCusp) (hU : UniformSectionFrameBounds W U) (s : ¬ TranslatedFrame K U f) (hr : f ∈ U) :
    ∃ (b : PolynomialIdentityWitness L W) (z : L) (a : W) (G h : K[X][Y]), SmoothMonicPlaneFrame f z b a G h ∧ b.exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.uniform_test_bound K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := exists_smooth_monic_plane_frame ν hb (mem_of_equal_column_choice ν.tr hU (uniform_frame_bounds_of_polynomial_identity b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem exists_analytic_section_of_not_translated (T : ν.IsMeromorphicUnitAtCusp) (hd : d ≠ 0) {C : Isr_100 K L} (hC : frame_valuation_condition_1 d C) {k : ℕ} {η : L}
    (hη : relative_derivation_pair_condition W d k (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η) (hU : UniformSectionFrameBounds W U) (s : ¬ TranslatedFrame K U f) (hr : f ∈ U) :
    ∃ c : AnalyticLocalSection K L m, c.φ = f ∧ c.point_coordinate_condition W U ∧ c.Num_100 W.toSubring Q ∧
      subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := exists_common_pairing_cone ν T hU s hr
  obtain ⟨h', c', shifted_commutator_sandwich_eq_zero, mul_106⟩ := weighted_finset_estimate ν c T hd ((chart_order_estimate ν c T hd hC).tangent_minor_cross_identity ν hd c.on c.exists_fraction_of_adjoin_eq hη)
  exact ⟨exists_chart_for_parameter_fiber ν z b G h', rfl, ⟨c.mem, c'.polynomial_adjoin_le_gen, fun _ i => log_height_le_of_local_bounds ν.tr hU (e ▸ c'.ring_le_of_generators_mem ν.tr i)⟩, shifted_commutator_sandwich_eq_zero, mul_106⟩

end w_arith.UniformTestBounds.ValuationExtensions
