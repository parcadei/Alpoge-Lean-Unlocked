module

public import P.ExistsResidueSpecialization_M80458
public import P.DifferentialCoverTransform_M59972
public import P.IntegralCoordinateLiftRelation_M04957

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

theorem ball_intervals_disjoint {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.tendsto_centered_value_log t) (h2 : μ ∈ E.g.tendsto_centered_value_log t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h1 h2
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem elimination_index_unique {i j j' : ℕ} (h : i ∈ E.eli_100 j) (h' : i ∈ E.eli_100 j') : j = j' := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem mem_real_slice_iff_1 {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendsto_centered_value_log i) : μ ∈ E.real_slice j ↔ i ∈ E.eli_100 j := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (ball_intervals_disjoint E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem false_of_mem_distinct_real_slices {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.real_slice j) (h2 : μ ∈ E.real_slice j') :
    False := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (elimination_index_unique E ht ((mem_real_slice_iff_1 E hμ).1 h2))

theorem measurable_set_real_slice_1 (j : ℕ) : MeasurableSet (E.real_slice j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc

theorem iterate_parameter_lt_bound {t j : ℕ} (ht : t ∈ E.eli_100 j) (hj : j < E.preserves_product_and_polynomial) : t < E.g.K := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.preserves_product_and_polynomial * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.canonical_order_change_frame, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem eq_zero_of_independent_aeval {j eventually_eq_of_equal_invariants : ℕ} {μ : ℝ} (h0 : μ ∈ E.real_slice eventually_eq_of_equal_invariants) (hj : j ≠ eventually_eq_of_equal_invariants) :
    (E.real_slice j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => false_of_mem_distinct_real_slices E hj h h0) _

theorem frame_evaluation_eq (v : PrimeSumParameters_1 L) {τ : L ≃ₐ[ℚ] L} {k eventually_eq_of_equal_invariants : ℕ} {μ : ℝ} (hj0 : eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial)
    (h0 : μ ∈ E.real_slice eventually_eq_of_equal_invariants) : E.frame_vanishing_and_independence v τ k μ = v τ eventually_eq_of_equal_invariants k := by
  unfold BlowupSequenceOpenCover.frame_vanishing_and_independence
  rw [Finset.sum_eq_single eventually_eq_of_equal_invariants]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [eq_zero_of_independent_aeval E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem frame_zero_outside_slices (v : PrimeSumParameters_1 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.preserves_product_and_polynomial, μ ∉ E.real_slice j) :
    E.frame_vanishing_and_independence v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem root_indicator_eq_ite (f : PolynomialListBounds L) {τ : L ≃ₐ[ℚ] L} {k eventually_eq_of_equal_invariants : ℕ} {μ : ℝ} (hj0 : eventually_eq_of_equal_invariants < E.preserves_product_and_polynomial)
    (h0 : μ ∈ E.real_slice eventually_eq_of_equal_invariants) : E.exists_multiple_of_eigenvalue_mem f τ k μ = if k < f τ eventually_eq_of_equal_invariants then 1 else 0 := by
  unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
  rw [Finset.sum_eq_single eventually_eq_of_equal_invariants]
  · by_cases hk : k < f τ eventually_eq_of_equal_invariants
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, eq_zero_of_independent_aeval E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem eigenvalue_term_eq_zero_off_slice (f : PolynomialListBounds L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.preserves_product_and_polynomial, μ ∉ E.real_slice j) :
    E.exists_multiple_of_eigenvalue_mem f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem mem_configuration_of_fixed (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.preserves_product_and_polynomial) : E.galois_index_step (τ, j) ∈ E.configuration_weight_sum := by
  classical
  unfold BlowupSequenceOpenCover.configuration_weight_sum
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem sum_update_add_old_1 (f : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.preserves_product_and_polynomial) (x : ℕ) :
    E.lie_word_functional_of_graph_condition (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.lie_word_functional_of_graph_condition f + x := by
  have h1 : ∀ g : PolynomialListBounds L, E.lie_word_functional_of_graph_condition g = (∑ j' ∈ Finset.range E.preserves_product_and_polynomial, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.preserves_product_and_polynomial, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.preserves_product_and_polynomial, φ j' = φ j + ∑ j' ∈ (Finset.range E.preserves_product_and_polynomial).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.preserves_product_and_polynomial,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.preserves_product_and_polynomial, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.preserves_product_and_polynomial).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.preserves_product_and_polynomial).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem card_galois_le_quarter : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.five_le_of_matrix_bound
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem index_le_half_scale : (E.preserves_product_and_polynomial : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.preserves_product_and_polynomial ≤ E.g.K := by
    rw [E.canonical_order_change_frame]
    exact Nat.mul_le_mul_right _ E.two_le_threshold
  have h2 : (2 * E.preserves_product_and_polynomial : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.filtration_mono]

theorem upsilon_le_one_add_twice : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_loc_11658 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < E.P := by linarith
  have h_le_110 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_lt_117]
    have := Real.exp_one_lt_d9
    linarith
  have ten_101 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.prime_pow_le
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos h_lt_117 _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ten_101
    linarith
  have hl := Real.log_le_log hpos ten_101
  rw [Real.log_pow, Real.log_mul h_lt_117.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt h_diff, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.number_field_measure_eq]
  have h_loc_22453 : Real.log E.sc.lo ≤ E.Z := E.parameter_eq_2.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos h_le_110)
  have h4 := mul_le_mul_of_nonneg_left h_le_110 h_diff
  push_cast at hl h3
  nlinarith

theorem le_ceil_fifth_power {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ map_zeta_ratio (by norm_num))).trans (Nat.le_ceil _))

theorem residue_specialization_apply_1 (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, com_125.Field.repr_lift_apply, Int.cast_natCast]

theorem residue_reindex_of_coordinate_agreement {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.slice_count r := by
  unfold BlowupSequenceOpenCover.top BlowupSequenceOpenCover.slice_count
  rw [← pow_add, Nat.add_sub_cancel' (le_ceil_fifth_power E hr)]

theorem residue_specialization_uniformization {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top)
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 (fun o => (X o, H o))) : siegel_uniformization_1 (exi_114 (E.exists_residue_specialization r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := residue_reindex_of_coordinate_agreement E hr
  have hres : E.exists_residue_specialization r X = fun o => reduce_coordinates (E.P ^ r) (X o) := by
    funext o j
    rw [residue_specialization_apply_1]
    rfl
  have hbij := FiniteResidueSets.reduce_lift_pair_identity E.w.D (E.P ^ r) (E.slice_count r) htop
  have hf : Function.Bijective (fun p : mem_of_coordinate_extension E.w.D E.top × mem_of_coordinate_extension E.w.D (E.slice_count r) =>
      ((reduce_coordinates (E.P ^ r) p.1, p.2), integral_coordinate_lift_1 (E.P ^ r) (E.slice_count r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := FiniteResidueSets.uniformization_comp_bijective h hf
  rw [hres]
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o => (reduce_coordinates (E.P ^ r) (X o), H o))
    (E' := fun o => integral_coordinate_lift_1 (E.P ^ r) (E.slice_count r) (X o)) hU

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_3

end

