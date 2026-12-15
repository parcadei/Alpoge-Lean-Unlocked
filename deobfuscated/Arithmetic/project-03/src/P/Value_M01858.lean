module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.EmbeddingBoundOfBoundedValues_M15454

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

namespace IntegralPolynomialHeights

open MvPolynomial NumberField Height Module

def value_1 (P B Z CompatibleTorsionAction W₁ k l δ d Δ c : ℝ) : ℝ :=
  let BoundedCoefficientFamily := CompatibleTorsionAction + B * W₁
  let ExtendedAuxiliaryPolynomialBounds := l + BoundedCoefficientFamily * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) + B + 1
  (P + 1) + (BoundedCoefficientFamily + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (BoundedCoefficientFamily + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + ExtendedAuxiliaryPolynomialBounds) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def arithmetic_complexity_sum (P B Z CompatibleTorsionAction W₁ k l δ d Δ c : ℕ) : ℕ :=
  let BoundedCoefficientFamily := CompatibleTorsionAction + B * W₁
  let ExtendedAuxiliaryPolynomialBounds := l + BoundedCoefficientFamily * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + ExtendedAuxiliaryPolynomialBounds) + Δ + 1) + B + 1
  (P + 1) + (BoundedCoefficientFamily + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (BoundedCoefficientFamily + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + ExtendedAuxiliaryPolynomialBounds) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma cast_value_eq_value (P B Z CompatibleTorsionAction W₁ k l δ d Δ c : ℕ) :
    ((arithmetic_complexity_sum P B Z CompatibleTorsionAction W₁ k l δ d Δ c : ℕ) : ℝ) = value_1 P B Z CompatibleTorsionAction W₁ k l δ d Δ c := by
  simp only [arithmetic_complexity_sum, value_1]
  push_cast
  ring

lemma value_nonneg {P B Z CompatibleTorsionAction W₁ k l δ d Δ c P' B' Z' h_arg_1203 W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (h_diff : 0 ≤ Z) (h_lt_325 : 0 ≤ CompatibleTorsionAction) (h_ne_zero_699 : 0 ≤ W₁) (matrix_comparison_of_local_data : 0 ≤ k)
    (hlo_200 : 0 ≤ l) (prime_bound_le : 0 ≤ δ) (has_matrix_derivative_at_ratio : 0 ≤ d) (h_ne_zero_829 : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (int_109 : Z ≤ Z') (hL : CompatibleTorsionAction ≤ h_arg_1203) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    value_1 P B Z CompatibleTorsionAction W₁ k l δ d Δ c ≤ value_1 P' B' Z' h_arg_1203 W₁' k' l' δ' d' Δ' c' := by
  have h_le_3726 : 0 ≤ P' := hP0.trans hP
  have h_ne_155 : 0 ≤ B' := hB0.trans hB
  have h_le_2732 : 0 ≤ Z' := h_diff.trans int_109
  have h_le_4169 : 0 ≤ h_arg_1203 := h_lt_325.trans hL
  have h_le_415 : 0 ≤ W₁' := h_ne_zero_699.trans hW
  have h_le_331 : 0 ≤ k' := matrix_comparison_of_local_data.trans hk
  have h_le_8110 : 0 ≤ l' := hlo_200.trans hl
  have h_le_5014 : 0 ≤ δ' := prime_bound_le.trans hδ
  have h_le_3240 : 0 ≤ d' := has_matrix_derivative_at_ratio.trans hd
  have h_le_2301 : 0 ≤ Δ' := h_ne_zero_829.trans hΔ
  have h_le_6229 : 0 ≤ c' := hc0.trans hc
  simp only [value_1]
  gcongr

lemma card_support_le_of_homogeneous {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma coeff_w_abs_le (𝒞 : Cone) {N : ℕ} (hs : 𝒞.jacobian_level_condition N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, h_le_4186, h_irred_9, h_lt_355, _, _, _, h_loc_14161, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (h_loc_14161 f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (card_support_le_of_homogeneous (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (h_loc_14161 f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def cone_scale_bound (𝒞 : Cone) (P B Z CompatibleTorsionAction lie_filtration_condition d K : ℕ) : ℝ :=
  value_1 P B Z CompatibleTorsionAction (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + lie_filtration_condition)) (Fintype.card 𝒞.Φ)

def bound (FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution : ℕ → ℕ) (N : ℕ) : ℕ :=
  arithmetic_complexity_sum (FP N) (ComplexMatrixHypotheses N) (witt_lift_matrix_condition N) (ComplexMatrixIdentities N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + BoundedIntegralSolution N)) N

lemma integral_bound_mono {FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.jacobian_level_condition N) (hd : d ≤ N) (hK : K ≤ N) :
    cone_scale_bound 𝒞 (FP N) (ComplexMatrixHypotheses N) (witt_lift_matrix_condition N) (ComplexMatrixIdentities N) (BoundedIntegralSolution N) d K ≤ bound FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution N := by
  have h_ne_zero_245 := coeff_w_abs_le 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, h_irred_9, h_lt_355, _, h_arg_3129, h_loc_21313, h_loc_14161, _⟩ := hs
  have h_le_6375 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => h_arg_3129 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N h_irred_9
    omega
  have exists_weighted_homogeneous_monic_relation : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (h_loc_14161 f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N h_lt_355)
  have exh_100 : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, cast_value_eq_value, cone_scale_bound]
  refine value_nonneg (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast h_loc_21313) exh_100
    (by exact_mod_cast exists_weighted_homogeneous_monic_relation) (by exact_mod_cast hd) ?_ (by exact_mod_cast h_lt_355)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma computable_bound_1 {FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable ComplexMatrixHypotheses) (int_109 : Computable witt_lift_matrix_condition) (hL : Computable ComplexMatrixIdentities) (hD : Computable BoundedIntegralSolution) :
    Computable (bound FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution) := by
  have log_height_add_le_of_finrank_le : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have ten_101 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution N
  simp only [bound, arithmetic_complexity_sum]
  repeat' first
    | apply log_height_add_le_of_finrank_le | apply hmul | apply ten_101 | exact hP | exact hB | exact int_109 | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma coordinate_height_mono {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : WeightedCoefficientTable 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.coordinate_height_condition C t y) :
    D.coordinate_height_condition C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_loc_19190, b₆, h_le_8812⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_le_8812 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, szp_100⟩ := h_loc_19190 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (szp_100 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, szp_100⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (szp_100 f).trans h₁⟩

lemma log_height_one_pair {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma exponential_scale_bound_1 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu exists_nonvanishing_differentiable_multiplier : ℝ} (hB' : 0 ≤ B') (h_le_7456 : B' < H')
    {N : ℕ} (lie_103 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_loc_19390 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (h_le_3400 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_mem_481 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (exists_nonvanishing_differentiable_multiplier * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ exists_nonvanishing_differentiable_multiplier * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|exists_nonvanishing_differentiable_multiplier| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |exists_nonvanishing_differentiable_multiplier| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_loc_20506 : (N : L') ≠ 0 := by exact_mod_cast lie_103.ne'
  have h_loc_19003 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have h_le_5243 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_loc_19003]; exact hN2
  set G : L' := (N : L') / s' with hG
  have hne_106 : G ≠ 0 := div_ne_zero h_loc_20506 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have height_linear_forms_le : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := h_loc_19390 φ
    rw [hnorm, div_le_iff₀ h_loc_19003]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_le_exp_of_log_le (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have hei_109 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := h_loc_19390 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ h_loc_19003]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_le_norm_of_le_log (by linarith) h1
  obtain ⟨A, hA1, hA2, complex_derivative_eq⟩ := h_mem_481 (fun f => u f / G) (B' + 1) (fun φ => by simpa using hei_109 φ)
    (fun φ f => (height_linear_forms_le φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_nat_cast_le_finrank_mul_log_2 N lie_103.ne').trans (mul_le_mul_of_nonneg_left h_le_5243 hn)
  have finite_family_of_valuation_bound : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine log_height_le_of_embeddings (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_loc_19390 φ
    exact norm_le_exp_of_log_le (h2 f)
  have h_le_2194 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (finite_family_of_valuation_bound f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, hne_106, ?_, fun φ => ⟨hei_109 φ, height_linear_forms_le φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : exists_nonvanishing_differentiable_multiplier * (B' + 1 + 1) ≤ |exists_nonvanishing_differentiable_multiplier| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [log_height_one_pair]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := h_loc_19390 φ₀
    have h_ne_zero_599 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul h_ne_zero_599
    have h_le_8395 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (finite_family_of_valuation_bound f) (h_le_3400 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN h_le_8395
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [log_height_one_pair]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_le_2194 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_loc_24386 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ exists_nonvanishing_differentiable_multiplier * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := complex_derivative_eq f
      _ ≤ |exists_nonvanishing_differentiable_multiplier| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_loc_24386
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

end IntegralPolynomialHeights

end w_arith.AbelianHeights_1
