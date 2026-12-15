import P.NormKroneckerEqMul_M14088

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def complex_coordinate_components (V : ValuationSubring K) (m : DerivationEmbeddingInvariance K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem valuation_sup_ne_zero (V : ValuationSubring K) (S : DerivationEmbeddingInvariance K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem coordinate_ne_zero_iff_valuation_one (V : ValuationSubring K) (m : DerivationEmbeddingInvariance K →₀ ℤ) : complex_coordinate_components V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (valuation_sup_ne_zero V S)

theorem coordinate_components_add (V : ValuationSubring K) (m m' : DerivationEmbeddingInvariance K →₀ ℤ) : complex_coordinate_components V (m + m') = complex_coordinate_components V m * complex_coordinate_components V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (valuation_sup_ne_zero V S) _ _

theorem coordinate_components_zsmul (V : ValuationSubring K) (n : ℕ) (m : DerivationEmbeddingInvariance K →₀ ℤ) : complex_coordinate_components V (n • m) = complex_coordinate_components V m ^ n := by
  induction n with
  | zero => simp [complex_coordinate_components]
  | succ n ih => rw [succ_nsmul, coordinate_components_add, ih, pow_succ]

theorem eq_of_pow_eq_pow {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem pow_le_pow_iff {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem general_position_mul {D D' : is_metric_interpolant K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition_1 D V u) (h' : GeneralPosition_1 D' V u') :
    GeneralPosition_1 (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = complex_coordinate_components V _
  change _ = complex_coordinate_components V _ at hu hu'
  rw [coordinate_components_add, coordinate_components_zsmul, coordinate_components_zsmul, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem valuation_eq_of_general_position {D : is_metric_interpolant K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition_1 D V u) (h' : GeneralPosition_1 D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = complex_coordinate_components V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply eq_of_pow_eq_pow (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← coordinate_components_zsmul, ← coordinate_components_zsmul, e]

theorem general_position_of_valuation_eq {D : is_metric_interpolant K} {V : ValuationSubring K} {u u' : K} (h : GeneralPosition_1 D V u)
    (e : V.valuation u' = V.valuation u) : GeneralPosition_1 D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem general_position_ne_zero {D : is_metric_interpolant K} {V : ValuationSubring K} {u : K} (h : GeneralPosition_1 D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact coordinate_ne_zero_iff_valuation_one V m (by rw [complex_coordinate_components, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem exists_witt_coefficients_of_support_bound (D : is_metric_interpolant K) (V : ValuationSubring K) : ∃ u, GeneralPosition_1 D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, general_position_mul h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (complex_coordinate_components V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem general_position_iff {D : is_metric_interpolant K} {V : ValuationSubring K} {u : K} : GeneralPosition_1 D V u ↔ V.valuation u = hom_100 D V :=
  ⟨fun h => valuation_eq_of_general_position h (Classical.epsilon_spec (exists_witt_coefficients_of_support_bound D V)),
    general_position_of_valuation_eq (Classical.epsilon_spec (exists_witt_coefficients_of_support_bound D V))⟩

theorem exists_valuation_realizer (D : is_metric_interpolant K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = hom_100 D V :=
  let ⟨u, h⟩ := exists_witt_coefficients_of_support_bound D V
  ⟨u, general_position_ne_zero h, general_position_iff.mp h⟩

theorem vanishing_bound_ne_zero (D : is_metric_interpolant K) (V : ValuationSubring K) : hom_100 D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := exists_valuation_realizer D V
  rw [← h]; simpa using h0

theorem homogeneous_vanishing_bound_pos (D : is_metric_interpolant K) (V : ValuationSubring K) : 0 < hom_100 D V := zero_lt_iff.mpr (vanishing_bound_ne_zero D V)

theorem vanishing_bound_add (D D' : is_metric_interpolant K) (V : ValuationSubring K) : hom_100 (D + D') V = hom_100 D V * hom_100 D' V := by
  obtain ⟨u, h⟩ := exists_witt_coefficients_of_support_bound D V
  obtain ⟨u', h'⟩ := exists_witt_coefficients_of_support_bound D' V
  rw [← general_position_iff.mp (general_position_mul h h'), map_mul, general_position_iff.mp h, general_position_iff.mp h']

theorem vanishing_bound_zero (V : ValuationSubring K) : hom_100 (0 : is_metric_interpolant K) V = 1 := by
  have := vanishing_bound_add (0 : is_metric_interpolant K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (vanishing_bound_ne_zero _ V)).mp this.symm

theorem vanishing_bound_neg (D : is_metric_interpolant K) (V : ValuationSubring K) : hom_100 (-D) V = (hom_100 D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← vanishing_bound_add, neg_add_cancel, vanishing_bound_zero])

theorem vanishing_bound_sub (D D' : is_metric_interpolant K) (V : ValuationSubring K) : hom_100 (D - D') V = hom_100 D V / hom_100 D' V := by
  rw [sub_eq_add_neg, vanishing_bound_add, vanishing_bound_neg, div_eq_mul_inv]

theorem vanishing_bound_nsmul (n : ℕ) (D : is_metric_interpolant K) (V : ValuationSubring K) : hom_100 ((n : ℚ) • D) V = hom_100 D V ^ n := by
  induction n with
  | zero => simp [vanishing_bound_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, vanishing_bound_add, ih, pow_succ]

theorem exists_uniform_sum_complexity_bound {ι : Type} (s : Finset ι) (D : ι → is_metric_interpolant K) (V : ValuationSubring K) :
    hom_100 (∑ i ∈ s, D i) V = ∏ i ∈ s, hom_100 (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [vanishing_bound_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, vanishing_bound_add, ih]

theorem homogeneous_bound_prod_pow {σ : Type} [Fintype σ] (M : σ → is_metric_interpolant K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    hom_100 (mono M α) V = ∏ i, hom_100 (M i) V ^ α i := by
  simp only [mono, exists_uniform_sum_complexity_bound, vanishing_bound_nsmul]

theorem valuation_bound_single (S : DerivationEmbeddingInvariance K) (V : ValuationSubring K) : hom_100 (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (general_position_iff.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem transport_mem_compact_chart {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : DerivationEmbeddingInvariance K, S.1 = Finset.univ.image s ∧ exists_multiple_of_eigenvalue_mem s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem valuation_bound_eq_sup {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    hom_100 (exists_multiple_of_eigenvalue_mem s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := transport_mem_compact_chart h
  rw [h2, valuation_bound_single, h1, Finset.sup_image]; rfl

theorem vanishing_iff_exists_bounded_section {D : is_metric_interpolant K} : EffectiveForm_1 L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ hom_100 D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, general_position_iff.mp hu, div_le_one₀ (homogeneous_vanishing_bound_pos D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, general_position_iff.mp hu, div_le_one₀ (homogeneous_vanishing_bound_pos D V)]

theorem effective_zero : EffectiveForm_1 L Ω (0 : is_metric_interpolant K) := vanishing_iff_exists_bounded_section.mpr ⟨1, one_ne_zero, fun V _ => by simp [vanishing_bound_zero]⟩

theorem effective_form_add {D D' : is_metric_interpolant K} (h : EffectiveForm_1 L Ω D) (h' : EffectiveForm_1 L Ω D') : EffectiveForm_1 L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := vanishing_iff_exists_bounded_section.mp h
  obtain ⟨s', h_loc_23187, hs'⟩ := vanishing_iff_exists_bounded_section.mp h'
  exact vanishing_iff_exists_bounded_section.mpr ⟨s * s', mul_ne_zero h0 h_loc_23187, fun V hV => by
    rw [map_mul, vanishing_bound_add]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem effective_form_smul {q : ℚ} (hq : 0 ≤ q) {D : is_metric_interpolant K} (h : EffectiveForm_1 L Ω D) : EffectiveForm_1 L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := vanishing_iff_exists_bounded_section.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine vanishing_iff_exists_bounded_section.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← pow_le_pow_iff q.den_nz, ← map_pow, hu, ← vanishing_bound_nsmul, e, vanishing_bound_nsmul, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem SamePowerClasses.polynomial_expression_bound_map_of_monomials {D D' : is_metric_interpolant K} (h : SamePowerClasses L Ω D D') : ParameterIdentities L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem ParameterIdentities.rfl {D : is_metric_interpolant K} : ParameterIdentities L Ω D D := SamePowerClasses.polynomial_expression_bound_map_of_monomials fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem ParameterIdentities.symm {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') : ParameterIdentities L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem ParameterIdentities.trans {D D' D'' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : ParameterIdentities L Ω D' D'') : ParameterIdentities L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_loc_23187, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_loc_23187, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem ParameterIdentities.add {D D' E E' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : ParameterIdentities L Ω E E') : ParameterIdentities L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_loc_23187, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h_loc_23187, fun V hV => by
    rw [vanishing_bound_add, vanishing_bound_add, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem ParameterIdentities.exi_106 {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') : ParameterIdentities L Ω (-D) (-D') := by
  have := h.symm.add (ParameterIdentities.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem ParameterIdentities.fg_adjoin_and_is_transcendence_basis {D D' E E' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : ParameterIdentities L Ω E E') : ParameterIdentities L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.exi_106

theorem ParameterIdentities.pol_100 {ι : Type} (s : Finset ι) {D D' : ι → is_metric_interpolant K} (h : ∀ i ∈ s, ParameterIdentities L Ω (D i) (D' i)) :
    ParameterIdentities L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ParameterIdentities.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem ParameterIdentities.effective_form_of_parameter_identities {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : EffectiveForm_1 L Ω D') : EffectiveForm_1 L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h_loc_23187, hs'⟩ := vanishing_iff_exists_bounded_section.mp h'
  exact vanishing_iff_exists_bounded_section.mpr ⟨s * s', mul_ne_zero h0 h_loc_23187, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem ParameterIdentities.exists_general_position_trace_data {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') : EffectiveForm_1 L Ω (D - D') :=
  (h.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl).effective_form_of_parameter_identities (by simpa using effective_zero)

variable {t : Ω} {x : K} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ}

theorem ParameterIdentities.right (hB : SymmetricIntersectionLaws L t x B) {D D' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (E : is_metric_interpolant K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.valued_matrix_criterion_1 S _ h.exists_general_position_trace_data
    have h2 := hB.valued_matrix_criterion_1 S _ h.symm.exists_general_position_trace_data
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem ParameterIdentities.both (hB : SymmetricIntersectionLaws L t x B) {D D' E E' : is_metric_interpolant K} (h : ParameterIdentities L Ω D D') (h' : ParameterIdentities L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
