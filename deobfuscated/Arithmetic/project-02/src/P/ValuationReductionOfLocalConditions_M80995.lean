import P.Bounded_M84505
import P.PowDvdOfMemSupSpan_M07041
import P.ExistsAnalyticInverseAdd_M67620

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing IntegralValuedExtension LocalFieldExtension
open scoped Classical
namespace FinsuppValuation
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}
  {d : Derivation K L L} {C : Isr_100 K L} {f η h_loc_230 : L}
  [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformGenerationHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem linear_combination_attains_height (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (ν : TranscendentalPlaceData W f Q) (hν : ν.ValuationPatchCover) (ht : ν.IsMeromorphicUnitAtCusp) :
    ∃ f' η, exists_bounded_irreducible_cover W f' = exists_bounded_irreducible_cover W f ∧ ControlledMovingFrame W Q d C f' η := by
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
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [eta_pos, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.filtration_data_of_injective_cast V ≤ ν.exi_118 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (valuation_extension_data_congr e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, deriv_mul_eventually (mul_ne_zero eta_pos eta_pos) (pow_ne_zero _ d0), deriv_mul_eventually eta_pos eta_pos, ← zpow_natCast, divisor_pow_1]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_frame_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem valuation_extension_derivative_bound (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (H : ControlledMovingFrame W Q d C f h_loc_230) (hη : η ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))))
    (hV : ∀ V ∈ exists_bounded_irreducible_cover W f, ∀ t, TranslatedFrame K V.V t → η / d t ^ 16 ∈ V.V) (V : ValuationExtensionWithFrame L W) (hf : f ∈ V.V) {t : L}
    (ht : TranslatedFrame K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : TranslatedFrame K V.V f
  · exact hV V c t ht
  obtain ⟨ν, inertia_action_of_finite_order, -⟩ := H.inertia_action_of_finite_order
  have ord : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.valuation_pow_degree_le_of_total_degree_le h_loc_230 = -(16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, local_order_eq_valuation_exponent, Finsupp.smul_apply 2, show (exists_monic_division_degree_bound K f)⁻ P = (exists_monic_division_degree_bound K f P)⁻ from rfl, local_order_eq_valuation_exponent,
      negPart_eq_zero.2 ((P.valuation_exponent_nonneg f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.exists_curve_derivation_bound K L W hW f m Q ν inertia_action_of_finite_order d C hd hC).2.2 16 h_loc_230 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (shifted_factor_product_ne_zero hd ν.tr)
  have q : η / h_loc_230 ∈ V.V := mem_of_section_frame V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.valuation_eq_exp_neg_valuation_exponent H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := uniform_bounds_of_equivariant_map g (h.coordinate_fiber K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ mem_subfield_of_algebraic_sequence] at this

end FinsuppValuation
open FinsuppValuation

theorem valuation_reduction_of_local_conditions (h : EtaleSpanCharts) : FiniteSpanBounds.box_parametrization_principle := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : UniformGenerationHypotheses := h.toUniformGenerationHypotheses
  obtain ⟨φ, h_loc_230, e, H⟩ := linear_combination_attains_height g hW hd hC ν hs ht
  have hV' : ∀ V ∈ exists_bounded_irreducible_cover W φ, ∀ t, TranslatedFrame K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (valuation_frame_ratio_eq_one g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (shifted_factor_product_ne_zero hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact valuation_extension_derivative_bound g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.inertia_action_of_finite_order
    exact valuation_extension_derivative_bound g hW hd hC (H.exi_104 g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end w_arith.UniformTestBounds.FiniteSpanBounds
