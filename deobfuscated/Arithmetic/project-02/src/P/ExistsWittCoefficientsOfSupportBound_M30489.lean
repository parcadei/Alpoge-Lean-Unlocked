import P.TangentMinorCrossIdentity_M60689

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtensions
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module ValuationRestriction_5
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem cover_inv_eq (hf : Transcendental K f) : exists_bounded_irreducible_cover W f⁻¹ = exists_bounded_irreducible_cover W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem bounded_reciprocal_transform (T : ν.IsMeromorphicUnitAtCusp) : ∃ ν' : TranscendentalPlaceData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.sum_abs_log_finite_places_le = ν.sum_abs_log_finite_places_le ∧ ν'.IsMeromorphicUnitAtCusp := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f) : V.dist_le_of_rare_residue_error f ≠ 0 := by simpa using residue_difference_ne_zero hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ exists_bounded_irreducible_cover W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.coordinate_mem j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.extended_coordinate_values (residue W a) ≠ 0 := by simpa using a0
    have le_one_sub_inv_mul := b.1.residue_ne_zero_iff_valuation_eq_one.1 (b.1.map_algebra_map_eq_algebra_map_residue a ▸ a3)
    rw [residue_sub_algebra_map hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((uniformizer_properties o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.red_sub (cover_inv_eq (W := W) ν.tr ▸ hb :).1 (valuation_le_iff_inv_mul_mem_comap.1 (by simp [le_one_sub_inv_mul])), b.1.red_inv_of_valuation_one le_one_sub_inv_mul,
      b.1.red_inv_of_valuation_one (b.1.residue_ne_zero_iff_valuation_eq_one.1 (u hb)), b.1.map_algebra_map_eq_algebra_map_residue, inv_sub_inv (u hb) a3, ← o]
    exact valuation_exponent_congr (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [cover_inv_eq ν.tr] at hb
    rw [b.1.red_inv_of_valuation_one (b.1.residue_ne_zero_iff_valuation_eq_one.1 (u hb)), ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : Isr_100 K L}

theorem exists_witt_coefficients_of_support_bound (T : ν.IsMeromorphicUnitAtCusp) (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (hU : UniformSectionFrameBounds W U) (s : ∀ x, ¬ TranslatedFrame K U x) :
    ∃ l, GeneralPosition_1 ν d C (exists_column_choice_for_det_product W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := exists_common_pairing_cone ν T hU (s _) hr
    exact ⟨_, e ▸ chart_order_estimate ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := bounded_reciprocal_transform ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := exists_common_pairing_cone ν' T' hU (s _) hr
    obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := chart_order_estimate ν' c T' hd hC
    rw [e, exists_local_coordinate_inverse ν.tr hU] at g2 lift_compatibility_of_intertwining
    refine ⟨_, g1, fun P i => g2 P ((exists_local_coordinate_inverse ν.tr (uniform_section_frame_of_valuation W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact lift_compatibility_of_intertwining b' (cover_inv_eq (W := W) ν.tr ▸ hb :) ((exists_local_coordinate_inverse ν.tr (uniform_frame_bounds_of_polynomial_identity b')).trans i)

def residue_relative_derivation (V : ValuationExtensionWithFrame L W) (b : PolynomialIdentityWitness L W) : Isr_100 (ResidueField W) V.extended_coordinate_values := if h : b.1 = V then field_range_le_of_ratios_generate (h ▸ b.2) else 0

theorem point_divisor_apply : residue_relative_derivation b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [residue_relative_derivation, Finsupp.single_apply]
  · simp [residue_relative_derivation, n]

theorem point_divisor_degree : (residue_relative_derivation V b).degree = if b.1 = V then 1 else 0 := by
  rw [residue_relative_derivation]; split_ifs <;> simp

theorem exists_cover_with_canonical_degree (T : ν.IsMeromorphicUnitAtCusp) (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) : ∃ c : ResidueDerivationData_1 W f,
    c.D = C + ∑ j, field_range_le_of_ratios_generate (Q j) + exists_monic_division_degree_bound K (d f) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, (c.E V).degree = 2 * V.g - 2 + ν.exi_118 V := by
  have (V : ValuationExtensionWithFrame L W) : ∃ δ E, V ∈ exists_bounded_irreducible_cover W f → residue_derivation_compatible d f V δ ∧ frame_valuation_condition_1 δ E := by
    by_cases hV : V ∈ exists_bounded_irreducible_cover W f
    · obtain ⟨δ, -, D⟩ := exists_compatible_residue_derivation hd hV
      exact ⟨δ, _, fun _ => ⟨D, (exists_frame_of_nonzero_derivation D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : UniformSectionFrameBounds W U) (s) := Classical.epsilon_spec (exists_witt_coefficients_of_support_bound ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => GeneralPosition_1 ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, residue_relative_derivation V b + ∑ j, residue_relative_derivation V (ν.sum_abs_log_finite_places_le j),
    fun b hb => (g _ (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b)).exists_adjoin_coeffs_of_valuation_cover ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (uniform_section_frame_of_valuation W P) (not_translated_frame_of_etale_factorization W P)
    rw [ord_div _ k.ne (shifted_factor_product_ne_zero hd ν.tr), k.tangent_finrank_eq_trdeg_of_adjoin_eq_top P rfl, Finsupp.add_apply, local_order_eq_valuation_exponent]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (uniform_frame_bounds_of_polynomial_identity b) (not_translated_frame b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, point_divisor_apply, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, point_divisor_degree, ((hE V hV).2.iff_exists_bounded_block_data (hE V hV).1.1).finrank_adjoin_le_card_of_galois_labels.1, Finset.sum_boole, add_assoc]
    rfl

end w_arith.UniformTestBounds.ValuationExtensions

namespace w_arith.UniformTestBounds
open ValuationRestriction_5 ValuationExtensions

theorem ratio_cover_of_plane_tests (h : EquivariantPlaneTests) : AffineRatioCover := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := exists_block_matrix_of_scale_conditions L h.toUniformPolynomialTestHypotheses hW
  exact ⟨bounded_reciprocal_transform ν T, exists_cover_with_canonical_degree ν T hd hC, fun k η hη U hU s hr => exists_analytic_section_of_not_translated ν T hd hC hη hU s hr⟩

end w_arith.UniformTestBounds
