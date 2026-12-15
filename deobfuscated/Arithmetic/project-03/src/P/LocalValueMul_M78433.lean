module
public import P.ExistsFiniteGeneratorsAffineImage_M23976

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma local_value_mul (hV : ded_100) {O : poi_100 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_1 O (x * z) = value_1 O x * value_1 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma value_sub (hV : ded_100) {O : poi_100 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_1 O (x - z) = value_1 O x - value_1 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma exists_chart_pair_evaluation {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = chart_pair_evaluation t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [chart_pair_evaluation]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [chart_pair_evaluation]⟩
  | algebraMap c => exact ⟨C (C c), by simp [chart_pair_evaluation]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [chart_pair_evaluation]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [chart_pair_evaluation]⟩

omit [NumberField F] in
lemma exists_common_degree_bound (A B : F[X][X]) : ∃ d, DegreeLe_1 A d ∧ DegreeLe_1 B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma derivation_chart_pair_evaluation {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (chart_pair_evaluation t y w) = chart_pair_evaluation t y w' + chart_pair_evaluation t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [chart_pair_evaluation, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [chart_pair_evaluation, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma decompose_of_eval_eval_eq_zero (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set weight_add := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - weight_add.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : weight_add.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ weight_add := by rw [dvd_iff_isRoot]; exact hb
  have is_unit_of_matrix_base_change : weight_add.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← is_unit_of_matrix_base_change, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma chart_pair_evaluation_local (hV : ded_100) {P : F[X][X]} {t y : K}
    (hM : IntegralProjectiveFamily P t y) {O : poi_100 F K} (h_mem_1748 : t ∈ O.1) (h_mem_1530 : y ∈ O.1)
    (hs : value_1 O (chart_pair_evaluation t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, chart_pair_evaluation t y w = (t - algebraMap F K (value_1 O t)) ^ k * o →
      ∃ u v : F[X][X], value_1 O (chart_pair_evaluation t y v) ≠ 0 ∧
        chart_pair_evaluation t y w * chart_pair_evaluation t y v = (t - algebraMap F K (value_1 O t)) ^ k * chart_pair_evaluation t y u := by
  set a := value_1 O t with ha
  set b := value_1 O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have h_loc_25075 : t - algebraMap F K a ∈ O.1 := sub_mem h_mem_1748 (hcst a)
  have h_le_4907 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_loc_12933 : value_1 O (t - algebraMap F K a) = 0 := by
    rw [value_sub hV h_mem_1748 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have exi_115 : ∀ w : F[X][X], chart_pair_evaluation t y w ∈ O.1 ∧
      value_1 O (chart_pair_evaluation t y w) = w.evalEval a b := fun w => residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 w
  have hP0 : chart_pair_evaluation t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := decompose_of_eval_eval_eq_zero a b P (by
    rw [← (exi_115 P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have h_ne_zero_620 : value_1 O (chart_pair_evaluation t y p₂) ≠ 0 := by
    rw [(exi_115 p₂).2, hp₂, ← (exi_115 (derivative P)).2]
    exact hs
  have h_loc_6106 : chart_pair_evaluation t y P = (t - algebraMap F K a) * chart_pair_evaluation t y p₁ +
      (y - algebraMap F K b) * chart_pair_evaluation t y p₂ := by
    conv_lhs => rw [hP]
    simp [chart_pair_evaluation]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [chart_pair_evaluation]⟩
    rw [(exi_115 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (exi_115 w).2, hw, local_value_mul hV (pow_mem h_loc_25075 _) ho, pow_succ,
        local_value_mul hV (pow_mem h_loc_25075 _) h_loc_25075, h_loc_12933]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := decompose_of_eval_eval_eq_zero a b w hwv
    have h_loc_24231 : chart_pair_evaluation t y w = (t - algebraMap F K a) * chart_pair_evaluation t y w₁ +
        (y - algebraMap F K b) * chart_pair_evaluation t y w₂ := by
      conv_lhs => rw [hw']
      simp [chart_pair_evaluation]
    have key : (t - algebraMap F K a) * chart_pair_evaluation t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * chart_pair_evaluation t y p₂)) := by
      have e1 : chart_pair_evaluation t y (w₁ * p₂ - w₂ * p₁) = chart_pair_evaluation t y w₁ * chart_pair_evaluation t y p₂ -
          chart_pair_evaluation t y w₂ * chart_pair_evaluation t y p₁ := by simp [chart_pair_evaluation]
      rw [e1]
      linear_combination (-(chart_pair_evaluation t y p₂)) * h_loc_24231 + (chart_pair_evaluation t y w₂) * h_loc_6106 -
        (chart_pair_evaluation t y w₂) * hP0 + (chart_pair_evaluation t y p₂) * hw
    obtain ⟨u, v, wed_100, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * chart_pair_evaluation t y p₂)
      (mul_mem ho (exi_115 p₂).1) (mul_left_cancel₀ h_le_4907 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : chart_pair_evaluation t y (p₂ * v) = chart_pair_evaluation t y p₂ * chart_pair_evaluation t y v := by simp [chart_pair_evaluation]
      rw [e2, local_value_mul hV (exi_115 p₂).1 (exi_115 v).1]
      exact mul_ne_zero h_ne_zero_620 wed_100
    · have e2 : chart_pair_evaluation t y (p₂ * v) = chart_pair_evaluation t y p₂ * chart_pair_evaluation t y v := by simp [chart_pair_evaluation]
      have e1 : chart_pair_evaluation t y (w₁ * p₂ - w₂ * p₁) = chart_pair_evaluation t y w₁ * chart_pair_evaluation t y p₂ -
          chart_pair_evaluation t y w₂ * chart_pair_evaluation t y p₁ := by simp [chart_pair_evaluation]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (chart_pair_evaluation t y p₂ * chart_pair_evaluation t y v) * h_loc_24231 -
        (chart_pair_evaluation t y w₂ * chart_pair_evaluation t y v) * h_loc_6106 + (chart_pair_evaluation t y w₂ * chart_pair_evaluation t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma derivation_preserves_regular_place (hV : ded_100) {P : F[X][X]} {t y : K} (hM : IntegralProjectiveFamily P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : poi_100 F K} (h_mem_1748 : t ∈ O.1) (h_mem_1530 : y ∈ O.1)
    (hs : value_1 O (chart_pair_evaluation t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := value_1 O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have exi_115 : ∀ w : F[X][X], chart_pair_evaluation t y w ∈ O.1 ∧
      value_1 O (chart_pair_evaluation t y w) = w.evalEval a (value_1 O y) := fun w => residue_chart_pair_evaluation hV h_mem_1748 h_mem_1530 w
  have h_le_4907 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hlo_117 : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := derivation_chart_pair_evaluation (y := y) hD P
    have hP0 : chart_pair_evaluation t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (value_inv hV (exi_115 (derivative P)).1 hs).1
    have eva_108 : chart_pair_evaluation t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(chart_pair_evaluation t y P') * (chart_pair_evaluation t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (exi_115 P').1) hinv
  have h_loc_19104 : ∀ w : F[X][X], D (chart_pair_evaluation t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := derivation_chart_pair_evaluation (y := y) hD w
    rw [hw']
    exact add_mem (exi_115 w').1 (mul_mem (exi_115 _).1 hlo_117)
  have period_pairing_add_left_1 : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 period_pairing_add_left_1
  obtain ⟨u₀, rfl⟩ := exists_chart_pair_evaluation hr
  obtain ⟨v₀, rfl⟩ := exists_chart_pair_evaluation hs'
  by_cases hv₀ : chart_pair_evaluation t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, h_loc_13041, h_loc_15804⟩ := exists_common_degree_bound P v₀
  obtain ⟨V, R, hR, -, h_loc_18732⟩ := exists_bounded_eliminant_2 hM h_loc_13041 h_loc_15804 hv₀
  obtain ⟨R₁, hR₁, h_loc_9963⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have h_ne_zero_208 : R₁.eval a ≠ 0 := by
    intro h
    exact h_loc_9963 (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := chart_pair_evaluation t y u₀ / chart_pair_evaluation t y v₀ with h_arg_5757
  have hfR : chart_pair_evaluation t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : chart_pair_evaluation t y (u₀ * V) = chart_pair_evaluation t y u₀ * chart_pair_evaluation t y V := by simp [chart_pair_evaluation]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, h_arg_5757]
    field_simp
    linear_combination (chart_pair_evaluation t y u₀) * h_loc_18732 + (chart_pair_evaluation t y u₀) * e2
  have h_mem_285 : aeval t R₁ ∈ O.1 := by
    have := (exi_115 (C R₁)).1
    simpa [chart_pair_evaluation] using this
  obtain ⟨u, v, wed_100, huv⟩ := chart_pair_evaluation_local hV hM h_mem_1748 h_mem_1530 hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf h_mem_285) hfR
  set q := chart_pair_evaluation t y (C R₁ * v) with hq
  have h_loc_5649 : q = aeval t R₁ * chart_pair_evaluation t y v := by rw [hq]; simp [chart_pair_evaluation]
  have hqv : value_1 O q ≠ 0 := by
    rw [(exi_115 _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (exi_115 v).2]
    exact mul_ne_zero h_ne_zero_208 wed_100
  have hfq : f * q = chart_pair_evaluation t y u := by
    rw [hfR] at huv
    rw [h_loc_5649]
    apply mul_left_cancel₀ (pow_ne_zero m h_le_4907)
    linear_combination huv
  have h_loc_19775 := (value_inv hV (exi_115 _).1 hqv).1
  have tan_101 : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (chart_pair_evaluation t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (h_loc_19104 u) (mul_mem hf (h_loc_19104 _))) h_loc_19775

end Corollaries_1.Curves_1.RelativeNumberFields
