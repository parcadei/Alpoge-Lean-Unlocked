import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K}

theorem composite_valuation_characterization (h : IntermediateFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : PolynomialIdentityWitness L W) :
    UniformSectionFrameBounds W b.ring ∧ ∀ x, ¬ TranslatedFrame K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem valuation_comparison_of_transcendental (h : IntermediateFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : ResidueDerivationData_1 W f) {x₀ x₁ : L} (h₀ : x₀ ∈ galois_double_theta_translate c.D) (h₁ : x₁ ∈ galois_double_theta_translate c.D) (m₀ : ∀ V ∈ exists_bounded_irreducible_cover W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ exists_bounded_irreducible_cover W f, x₁ ∈ V.V) (polynomial_differentiation_bound : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f →
      b.2.1 (b.1.dist_le_of_rare_residue_error x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.dist_le_of_rare_residue_error x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : UniformSectionFrameBounds W U) (hm : ¬ TranslatedFrame K U f) :
    x₀ / c.t (exists_column_choice_for_det_product W f U) ∈ exists_column_choice_for_det_product W f U ∧ x₁ / c.t (exists_column_choice_for_det_product W f U) ∈ exists_column_choice_for_det_product W f U ∧
      ((x₀ / c.t (exists_column_choice_for_det_product W f U))⁻¹ ∈ exists_column_choice_for_det_product W f U ∨ (x₁ / c.t (exists_column_choice_for_det_product W f U))⁻¹ ∈ exists_column_choice_for_det_product W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.uniform_test_bound K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨h_le_6021, hB⟩ := composite_valuation_characterization h hW b
  have key : ∀ x, x ∈ galois_double_theta_translate c.D → (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) →
      b.2.1 (b.1.dist_le_of_rare_residue_error x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.exists_column_choice_for_det_product f))⁻¹ ∈ b.exists_column_choice_for_det_product f := by
    intro x hx homogeneous_relation_matrix ex
    have mem : x / c.t (b.exists_column_choice_for_det_product f) ∈ b.exists_column_choice_for_det_product f := by rw [hb]; exact (s2 x hx homogeneous_relation_matrix).1 U hU hm
    obtain ⟨-, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (h.integral_valuation_test K L W hW f hf) b.ring h_le_6021
    refine integer_ring_criterion_of_saturation _ mem ?_
    have hu := c.unit b hb1
    have product_function_ne_zero : b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)) ≠ 0 := b.1.residue_ne_zero_iff_valuation_eq_one.2 hu
    have filtered_prime_power_condition : b.2.1 (b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.valuation_eq_exp_neg_valuation_exponent product_function_ne_zero, c.closed b hb1]
    have r : b.1.dist_le_of_rare_residue_error (x / c.t (b.exists_column_choice_for_det_product f)) = b.1.dist_le_of_rare_residue_error x / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)) := b.1.reduction_div_of_unit (homogeneous_relation_matrix _ hb1) hu
    have v1 : b.2.1 (b.1.dist_le_of_rare_residue_error (x / c.t (b.exists_column_choice_for_det_product f))) = 1 := by
      rw [r, map_div₀, ex, filtered_prime_power_condition, div_self WithZero.exp_ne_zero]
    have matrix_norm_lt_iff : ¬ b.ring.valuation (x / c.t (b.exists_column_choice_for_det_product f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (curve_point_vanishing_of_fiber_hypotheses mem)) (not_lt.1 matrix_norm_lt_iff)
  rcases polynomial_differentiation_bound b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem valuation_comparison_of_field_test (h : IntermediateFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → f' ∈ exists_column_choice_for_det_product W f U ∨ f'⁻¹ ∈ exists_column_choice_for_det_product W f U)
    (wed_100 : ∀ V ∈ exists_bounded_irreducible_cover W f, TranslatedFrame K V.V f') : exists_bounded_irreducible_cover W f' = exists_bounded_irreducible_cover W f := by
  ext V
  refine ⟨fun hV => ?_, wed_100 V⟩
  by_contra hn
  have polynomial_reduction_of_finite_count := ((h.integral_valuation_test K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ exists_column_choice_for_det_product W f V.V, ¬ TranslatedFrame K V.V x := fun x hx h_le_8669 => by
    obtain ⟨a, -, ha⟩ := polynomial_reduction_of_finite_count x hx
    exact not_le.2 ha (h_le_8669.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ exists_bounded_irreducible_cover W f'⁻¹ by rw [this]; exact hV)

theorem valuation_test_of_transcendental (h : IntermediateFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → f' ∈ exists_column_choice_for_det_product W f U ∨ f'⁻¹ ∈ exists_column_choice_for_det_product W f U)
    {U U' : ValuationSubring L} (hU : UniformSectionFrameBounds W U) (hm : ¬ TranslatedFrame K U f) (hU' : UniformSectionFrameBounds W U')
    (e : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U') : exists_column_choice_for_det_product W f' U = exists_column_choice_for_det_product W f' U' :=
  (((h.integral_valuation_test K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : IntermediateFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}
    (ν : TranscendentalPlaceData W f Q) (hf' : Transcendental K f') (hc : exists_bounded_irreducible_cover W f' = exists_bounded_irreducible_cover W f)
    (hl : ∀ U, UniformSectionFrameBounds W U → ¬ TranslatedFrame K U f → f' ∈ exists_column_choice_for_det_product W f U ∨ f'⁻¹ ∈ exists_column_choice_for_det_product W f U) : TranscendentalPlaceData W f' Q where
  N := ν.N
  sum_abs_log_finite_places_le := ν.sum_abs_log_finite_places_le
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  coordinate_mem j := hc ▸ ν.coordinate_mem j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, valuation_test_of_transcendental h hW ν.tr hf' hl (composite_valuation_characterization h hW b').1 ((composite_valuation_characterization h hW b').2 f).1
      (composite_valuation_characterization h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := valuation_test_of_transcendental h hW ν.tr hf' hl (composite_valuation_characterization h hW _).1 ((composite_valuation_characterization h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end w_arith.UniformTestBounds.ValuationSubmodules
