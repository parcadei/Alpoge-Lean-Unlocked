import P.Bounded_M84505

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical
namespace ValuationSupport
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}

theorem scale_estimate_of_admissible (ν : TranscendentalPlaceData W f Q) (V : ValuationExtensionWithFrame L W) : ν.filtration_data_of_injective_cast V ≤ ν.exi_118 V := by
  unfold TranscendentalPlaceData.exi_118; omega

theorem local_index_lt_specialization_bound (ν : TranscendentalPlaceData W f Q) (i : Fin m) : ν.filtration_data_of_injective_cast (ν.sum_abs_log_finite_places_le i).1 < ν.exi_118 (ν.sum_abs_log_finite_places_le i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.sum_abs_log_finite_places_le j).1 = (ν.sum_abs_log_finite_places_le i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold TranscendentalPlaceData.exi_118; omega

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L]

theorem exists_branched_fibers_and_pullback (h : IndependentTripleSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (exi_138 : 3 < 2 * prime_matrix_condition_of_siegel_geometry K L + m)
    {V₀ : ValuationExtensionWithFrame L W} (h₀ : V₀ ∈ exists_bounded_irreducible_cover W f) (wt : 2 * V₀.g - 2 + ν.exi_118 V₀ ≤ 1) (lt : ν.filtration_data_of_injective_cast V₀ < ν.exi_118 V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.exists_column_choice_for_det_product f = a'.exists_column_choice_for_det_product f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have lie_102 := ν.count
  obtain ⟨b, b', hb, mb', l, h_ne_zero_16⟩ : ∃ b b' : PolynomialIdentityWitness L W, b.1 = V₀ ∧ b'.1 ∈ exists_bounded_irreducible_cover W f ∧ b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [TranscendentalPlaceData.exi_118, TranscendentalPlaceData.filtration_data_of_injective_cast, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.sum_abs_log_finite_places_le j).1 = V₀ from e.ge (ν.coordinate_mem j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at lie_102
    omega
  have ne : b ≠ b' := fun e => h_ne_zero_16 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold TranscendentalPlaceData.filtration_data_of_injective_cast at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have image_mem_of_dual_frames : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have extend_rational_matrix_algebra := (image_mem_of_dual_frames b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, extend_rational_matrix_algebra⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.exists_column_choice_for_det_product f = d.exists_column_choice_for_det_product f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => h_ne_zero_16 (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, extend_rational_matrix_algebra, c, (image_mem_of_dual_frames _).2 ⟨a, p⟩, c', (image_mem_of_dual_frames _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem exists_adjoin_coeffs_of_valuation_cover (h : IndependentTripleSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (T : ν.IsMeromorphicUnitAtCusp) (i : Fin m)
    (c : ResidueDerivationData_1 W f) (e : ∀ P, frobenius_lift_compatibility ν i P → c.D P = 0) {z : L} (hz : z ∈ galois_double_theta_translate c.D) (hV : z ∈ (ν.sum_abs_log_finite_places_le i).1.V)
    (v : (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) = exp (c.E (ν.sum_abs_log_finite_places_le i).1 (ν.sum_abs_log_finite_places_le i).2)) : subring_element_condition (absolute_value_subring_1 ν i) z := by
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero, -, closed_pair_orbit_bound⟩ := h.finite_span_bound K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.integral_valuation_test K L W hW f ν.tr _ (hb (ν.sum_abs_log_finite_places_le i)).1
  have u := c.unit _ (ν.coordinate_mem i)
  have t0 : c.t (absolute_value_subring_1 ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (absolute_value_subring_1 ν i))⁻¹ ∈ absolute_value_subring_1 ν i := (projection_eq_of_bracket_eq_zero _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.valuation_eq_exp_neg_valuation_exponent t0, ← q, ← c.tangent_finrank_eq_trdeg_of_adjoin_eq_top, e P q]; simp⟩
  have a' := (closed_pair_orbit_bound _ a).2.2.1
  rw [(ν.sum_abs_log_finite_places_le i).1.red_inv_of_valuation_one u, map_inv₀, (ν.sum_abs_log_finite_places_le i).2.valuation_eq_exp_neg_valuation_exponent ((ν.sum_abs_log_finite_places_le i).1.residue_ne_zero_iff_valuation_eq_one.2 u), ← c.closed _ (ν.coordinate_mem i),
    ← v] at a'
  have m : z ∈ absolute_value_subring_1 ν i := (projection_eq_of_bracket_eq_zero _).2 ⟨hV, fun P q => by simpa [e P q] using mem_divisor_space_iff.1 hz P⟩
  refine ⟨fun q => by simpa [q, ValuationExtensionWithFrame.ad_mul_vec_eq_zero_map] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end ValuationSupport
open ValuationSupport

theorem singular_etale_chart_of_triple_bounds (h : IndependentTripleSpanBounds) : FiniteSpanBounds.CommonFormallyEtaleHypersurfaceChart := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st exi_138 d C hd hC
  obtain ⟨-, p2, -, transpose_mul_form_eq_form_mul, -⟩ := h.finite_span_bound K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.exists_curve_derivation_bound K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.exists_theta_mem_mul_with_smul_identity K L W hW f m Q ν).2 _ (ν.coordinate_mem i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.exi_118 V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j) - field_range_le_of_ratios_generate (Q i)) : Isr_100 K L) P + 16 * P.valuation_pow_degree_le_of_total_degree_le (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, local_order_eq_valuation_exponent, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.independent_triple K L W hW f m Q ν c _ (ν.coordinate_mem i) (ν.off i) (fun V a q => by
    have := st V a
    have := scale_estimate_of_admissible ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.coordinate_mem i)
    have lt := local_index_lt_specialization_bound ν i
    rw [deg _ (ν.coordinate_mem i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.sum_abs_log_finite_places_le i).1.g - 2 + ν.exi_118 (ν.sum_abs_log_finite_places_le i).1 ≤ 1
    · obtain ⟨g, s⟩ := exists_branched_fibers_and_pullback h hW ν exi_138 (ν.coordinate_mem i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := shifted_factor_product_ne_zero hd ν.tr
  refine ⟨z * d f ^ 16, mem_divisor_space_iff.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.valuation_eq_exp_neg_valuation_exponent d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (mem_divisor_space_iff.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, exists_adjoin_coeffs_of_valuation_cover h hW ν T i c (fun P q => ?_) hz (r _ (ν.coordinate_mem i)) v⟩
  have o : P.valuation_pow_degree_le_of_total_degree_le (d f) = -C P := by
    have := (valuation_derivative_uniformizer_1 hd P (transpose_mul_form_eq_form_mul P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, this, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  have s : (∑ j, field_range_le_of_ratios_generate (Q j) : Isr_100 K L) P = field_range_le_of_ratios_generate (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.coordinate_mem j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end w_arith.UniformTestBounds.FiniteSpanBounds
