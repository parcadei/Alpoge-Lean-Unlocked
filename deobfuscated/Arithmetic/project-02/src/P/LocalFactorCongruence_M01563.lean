import P.ProjectiveImageCriterion_M96391
import P.MemPlaceRingIff_M59725
import P.GaloisDimensionEq_M04669
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.ValuativeSubspaces.dyadic_derivation_condition

open IntermediateFieldIndependence_2 uniform_ideal_estimate
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem place_indicator_apply_1 (T : Finset (Place_1 k F)) (y : Place_1 k F) : homogeneous_system_of_integral_extension T y = if y ∈ T then 1 else 0 :=
  divisor_sum_single_apply T 1 y

theorem weight_single_1 (y : Place_1 k F) (n : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem weighted_multiindices_insert {T : Finset (Place_1 k F)} {y : Place_1 k F} (h : y ∉ T) :
    homogeneous_system_of_integral_extension (insert y T) = Finsupp.single y 1 + homogeneous_system_of_integral_extension T := Finset.sum_insert h

variable [IsCurveFunctionField k F]

theorem integral_system_rank_eq_card (T : Finset (Place_1 k F)) : (homogeneous_system_of_integral_extension T).finrank_adjoin_le_card_of_galois_labels = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [homogeneous_system_of_integral_extension, CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | insert y T h ih =>
    rw [weighted_multiindices_insert h, CartierDivisor.support_partial_degree_add, ih, weight_single_1, Finset.card_insert_of_notMem h]; push_cast; ring

theorem adjoint_bound_mono {E E' : CartierDivisor k F} (h : E ≤ E') : E.finrank_adjoin_le_card_of_galois_labels ≤ E'.finrank_adjoin_le_card_of_galois_labels := by
  have : 0 ≤ (E' - E).finrank_adjoin_le_card_of_galois_labels := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1] at this
  omega

theorem mem_riemann_roch_zero (cl : Bou_101) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : Place_1 k F, y.finrank_le_sum_local_contributions (-(n * X.K y)) q := by
  simp [mem_place_ring_iff cl]

theorem mem_homogeneous_system_iff (cl : Bou_101) {n : ℤ} {q : F} {T : Finset (Place_1 k F)} :
    q ∈ X.R n (-homogeneous_system_of_integral_extension T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, padic_matrix_polynomial_condition X n y q := by
  rw [mem_place_ring_iff cl, mem_riemann_roch_zero cl]
  simp only [Finsupp.neg_apply, neg_neg, place_indicator_apply_1]
  refine ⟨fun h => ⟨fun y => y.place_order_antitone ?_ (h y), fun y hy => by simpa [hy, padic_matrix_polynomial_condition] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem mem_cubic_space_of_coeff_eq (cl : Bou_101) {S : Set (Place_1 k F)} {q : F} (h : q ∈ eq_of_coefficient_map_eq X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((mem_homogeneous_system_iff cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem valuation_of_local_condition (cl : Bou_101) {n : ℤ} {q : F} {y : Place_1 k F} (hq : q ∈ X.R n 0) (h : ¬padic_matrix_polynomial_condition X n y q) :
    q ≠ 0 ∧ y.valuation_pow_degree_le_of_total_degree_le q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.filtration_iff_le_valuation h0).1 ((mem_riemann_roch_zero cl).1 hq y)
  rw [padic_matrix_polynomial_condition, y.filtration_iff_le_valuation h0] at h
  exact ⟨h0, by omega⟩

theorem local_quotient_estimate (cl : Bou_101) {n : ℤ} {q q' : F} {y : Place_1 k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬padic_matrix_polynomial_condition X n y q') : y.finrank_le_sum_local_contributions 0 (q / q') := by
  obtain ⟨h0, h1⟩ := valuation_of_local_condition cl hq' h
  rcases (mem_riemann_roch_zero cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.ord_div cl.intermediate_field_polynomial_condition_holds_6 h3 h0]; omega)

theorem padic_condition_smul_iff (cl : Bou_101) {n : ℤ} {q : F} {y : Place_1 k F} {c : k} (hc : c ≠ 0) :
    padic_matrix_polynomial_condition X n y (c • q) ↔ padic_matrix_polynomial_condition X n y q :=
  ⟨fun h => by simpa [hc, padic_matrix_polynomial_condition] using local_bound_const_mul_1 cl c⁻¹ h, local_bound_const_mul_1 cl c⟩

theorem exists_integral_fraction_of_valuation_le_one (cl : Bou_101) {y : Place_1 k F} (c : k) {f : F} (hf : y.finrank_le_sum_local_contributions 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.residue_congr_mul cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (y.constant_regular_at_place cl.field_algebra_condition c) hf,
    y.constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31]

theorem reduction_zero_iff_order (cl : Bou_101) {y : Place_1 k F} {f : F} (hf : y.finrank_le_sum_local_contributions 0 f) : y.val f = 0 ↔ y.finrank_le_sum_local_contributions 1 f :=
  ⟨fun h => by simpa [h] using y.sub_residue_mem_next cl.field_extension_condition_31 hf,
    fun h => y.transfer_of_surjective_reindexing cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (by simpa using h)⟩

theorem pullback_place_iff (H : ValuativeInterpolationHypotheses) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : Place_1 k F) :
    padic_matrix_polynomial_condition X n y q ↔ eval_two_relation_of_algebraic_coefficients X n y.exists_bounded_homogeneous_reduction y 0 q = 0 := by
  have hz := y.rec_101 H.has_100.algebraic_extension_condition_3
  have h0 := (local_order_iff_coeff_vanish X H.trace.integral_matrix_condition_23 hz n 0 q).1 (by simpa using (mem_riemann_roch_zero H.has_100).1 hq y)
  rw [padic_matrix_polynomial_condition, local_order_iff_coeff_vanish X H.trace.integral_matrix_condition_23 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem eq_zero_of_infinite_zeros_fwd_diff (cl : Bou_101) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : CartierDivisor k F,
    E = hol_100 k q + n • X.K ∧ 0 ≤ E ∧ E.finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) ∧ (∀ y, E y = y.valuation_pow_degree_le_of_total_degree_le q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ padic_matrix_polynomial_condition X n y q := by
  have h1 : ∀ y, (hol_100 k q + n • X.K) y = y.valuation_pow_degree_le_of_total_degree_le q + n * X.K y := fun y => by simp [holomorphic_order_eq_valuation_exponent cl.algebraic_relation h0]
  have h2 := fun y : Place_1 k F => (y.filtration_iff_le_valuation h0).1 ((mem_riemann_roch_zero cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, cl.algebra_condition_12 k F q h0, cl.algebraic_extension_condition_2 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, padic_matrix_polynomial_condition, y.filtration_iff_le_valuation h0]; omega

theorem card_support_le_of_homogeneous {E : CartierDivisor k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels := by
  rw [← integral_system_rank_eq_card]
  refine adjoint_bound_mono fun y => ?_
  have := h y
  rw [place_indicator_apply_1]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem exists_basis_divisor_space (cl : Bou_101) (n : ℤ) (E : CartierDivisor k F) : ∃ (r : ℕ) (e : Fin r → F), independent_mod_submodule k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.field_algebra_condition_18 k F _
  ⟨_, _, adapted_coordinates_span _⟩

end

theorem PeriodPairCorrespondence.local_factor_congruence {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) {v : V} (wed_100 : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, h_loc_1051⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 wed_100
  rw [h_loc_1051 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem weighted_subspace_height_nonneg (H : ValuativeInterpolationHypotheses) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {t : Ω} (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (C : witt_homogeneous_certificate L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ weighted_subspace_height (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.intermediate_valuation_condition_26 L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold witt_homogeneous_certificate.mem_level_three_of_related at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end w_arith.ValuativeSubspaces.dyadic_derivation_condition
