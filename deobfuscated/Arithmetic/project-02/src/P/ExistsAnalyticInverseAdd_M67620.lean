import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds.IntegralValuedExtension
open has_bounded_polynomial_representation.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}
  {d : Derivation K L L} {C : Isr_100 K L} {f η : L}

variable (W Q d C f η) in
structure ControlledMovingFrame : Prop where
  inertia_action_of_finite_order : ∃ ν : TranscendentalPlaceData W f Q, ν.IsMeromorphicUnitAtCusp ∧
    ∀ V ∈ exists_bounded_irreducible_cover W f, 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error f))⁻.degree
  ne : η ≠ 0
  div : exists_monic_division_degree_bound K η + 16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j)) = 2 • (exists_monic_division_degree_bound K f)⁻
  unit : ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation (η / d f ^ 16) = 1

theorem valuation_of_nonzero_constant_coeff {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem valuation_eq_one_of_translated_frame {U : ValuationSubring L} {x : L} (h : TranslatedFrame K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem valuation_extension_data_congr {f' : L} {ν : TranscendentalPlaceData W f Q} {ν' : TranscendentalPlaceData W f' Q} (h : ν'.N = ν.N) (h' : ν'.sum_abs_log_finite_places_le = ν.sum_abs_log_finite_places_le)
    (V : ValuationExtensionWithFrame L W) : ν'.filtration_data_of_injective_cast V = ν.filtration_data_of_injective_cast V ∧ ν'.exi_118 V = ν.exi_118 V := by
  simp only [TranscendentalPlaceData.exi_118, TranscendentalPlaceData.filtration_data_of_injective_cast, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformGenerationHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem valuation_frame_ratio_eq_one (hd : d ≠ 0) (V : ValuationExtensionWithFrame L W) {x y : L} (hx : TranslatedFrame K V.V x) (hy : TranslatedFrame K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨frame_residual, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact valuation_of_nonzero_constant_coeff (div_ne_zero x0 frame_residual) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem exists_common_denominator_finset (hQ : Function.Injective Q) (hg : 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m) :
    ∃ (f : L) (ν : TranscendentalPlaceData W f Q), ν.ValuationPatchCover := by
  obtain ⟨f, ⟨ν⟩⟩ := h.intermediate_field_valuation_condition_55 K L W hW m Q hQ
  induction e : (exists_bounded_irreducible_cover W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.ValuationPatchCover
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem exists_meromorphic_unit_at_cusp_1 (ν : TranscendentalPlaceData W f Q) (hν : ν.ValuationPatchCover) : ∃ (f : L) (ν : TranscendentalPlaceData W f Q), ν.ValuationPatchCover ∧ ν.IsMeromorphicUnitAtCusp := by
  obtain ⟨-, ⟨c, -, -, hc⟩, exists_ring_maps_with_nilpotent_images⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.exi_118 V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := exists_ring_maps_with_nilpotent_images c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.homogeneous_zero_of_linear_tests K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := finite_dimensional_adjoin_transcendental tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, degree_eq_finrank tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(valuation_extension_data_congr e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem exists_controlled_moving_frame (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (ν : TranscendentalPlaceData W f Q) (hν : ν.ValuationPatchCover) (ht : ν.IsMeromorphicUnitAtCusp) :
    ∃ f η, ControlledMovingFrame W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.exists_curve_derivation_bound K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ exists_bounded_irreducible_cover W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.exi_118 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.homogeneous_zero_of_linear_tests K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, h_ne_zero_1096⟩ := (h.closure K L W hW f ν.tr).2.1
  have eta_pos : η ≠ 0 := fun z => by simpa [z] using (hV V₀ h_ne_zero_1096).1
  have d0 := shifted_factor_product_ne_zero hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [eta_pos, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.filtration_data_of_injective_cast V ≤ ν.exi_118 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (valuation_extension_data_congr e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, deriv_mul_eventually (mul_ne_zero eta_pos eta_pos) (pow_ne_zero _ d0), deriv_mul_eventually eta_pos eta_pos, ← zpow_natCast, divisor_pow_1]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_frame_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem ControlledMovingFrame.exi_104 (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (H : ControlledMovingFrame W Q d C f η) : ControlledMovingFrame W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.inertia_action_of_finite_order
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.exists_curve_derivation_bound K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have pair_eq_code_of_equality : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ pair_eq_code_of_equality), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(valuation_extension_data_congr e₁ e₂ V).1, V.red_inv_of_valuation_one (valuation_eq_one_of_translated_frame hf), ← zpow_neg_one, divisor_pow_1, neg_one_zsmul, negPart_neg,
      positive_divisor_degree_eq_finrank tr, ← degree_eq_finrank tr]
    exact deg V hf
  · rw [deriv_mul_eventually H.ne (pow_ne_zero _ pair_eq_code_of_equality), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, divisor_pow_1, divisor_pow_1,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (exists_monic_division_degree_bound K f))]
    module
  · have hf' : V ∈ exists_bounded_irreducible_cover W f := e ▸ hf
    have d0 := shifted_factor_product_ne_zero hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', valuation_eq_one_of_translated_frame hf', valuation_frame_ratio_eq_one h hW hd V hf' hf]
    simp

end w_arith.UniformTestBounds.IntegralValuedExtension
