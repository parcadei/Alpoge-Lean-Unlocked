import P.CompactChartDensityGluing_M34223

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

section idempotent_transform_condition

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem log_deriv_mul (δ : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_derivative_inv (δ : Derivation ℚ K K) {x : K} (hx : x ≠ 0) : δ x⁻¹ / x⁻¹ = -(δ x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_zpow (δ : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (a : ℤ) :
    δ (y ^ a) / y ^ a = a * (δ y / y) := by
  refine Int.induction_on a (by simp) (fun k ih => ?_) fun k ih => ?_
  · rw [zpow_add_one₀ hy, log_deriv_mul δ (zpow_ne_zero _ hy) hy, ih]
    push_cast
    ring
  · rw [zpow_sub_one₀ hy, log_deriv_mul δ (zpow_ne_zero _ hy) (inv_ne_zero hy), ih, log_derivative_inv δ hy]
    push_cast
    ring

variable (O : ValuationSubring K)

omit [CharZero K] in
theorem coe_padic_unit_inv (e : Oˣ) : (((e⁻¹ : Oˣ) : O) : K) = ((e : O) : K)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one])

omit [CharZero K] in
theorem exists_uniformizer_zpow_mul_unit_1 [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ (a : ℤ) (e : Oˣ), x = (π : K) ^ a * ((e : O) : K) := by
  rcases O.mem_or_inv_mem x with h | h
  · have h0 : (⟨x, h⟩ : O) ≠ 0 := fun h0 => hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    exact ⟨k, e, by rw [hx', zpow_natCast, mul_comm]⟩
  · have h0 : (⟨x⁻¹, h⟩ : O) ≠ 0 := fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x⁻¹ = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    refine ⟨-k, e⁻¹, ?_⟩
    rw [← inv_inv x, hx', mul_inv, zpow_neg, zpow_natCast, coe_padic_unit_inv, mul_comm]

omit [CharZero K] in
theorem det_eq_zero_of_proportional_rows {M : Matrix (Fin n) (Fin n) K} {l₁ l₂ : Fin n} (h12 : l₁ ≠ l₂)
    {p : Fin n → K} {c₁ c₂ : K} (h1 : M l₁ = c₁ • p) (h2 : M l₂ = c₂ • p) : M.det = 0 := by
  by_cases hc : c₁ = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero l₁ fun j => by simp [h1, hc]
  · rw [← Matrix.det_updateRow_add_smul_self M h12.symm (-(c₂ / c₁))]
    refine Matrix.det_eq_zero_of_row_eq_zero l₂ fun j => ?_
    simp only [Matrix.updateRow_self, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

variable (D : Fin n → Derivation ℚ K K)

theorem valuation_chart_eq_derivative_matrix {u : Fin n → K} (hu : ∀ l, O.valuation (u l) = 1) :
    O.valuation (compact_chart_density_gluing D u) = O.valuation (exists_section_derivative_matrix D u) := by
  rw [log_derivative_eq_derivative_mul_inv_prod, map_mul, map_inv₀, map_prod, Finset.prod_eq_one fun l _ => hu l, inv_one, mul_one]

theorem valuation_gluing_le_derivative [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {u : Fin n → K}
    (hu : ∀ l, u l ≠ 0) :
    ∃ w : Fin n → K, (∀ l, w l ∈ O) ∧ O.valuation (π : K) * O.valuation (compact_chart_density_gluing D u) ≤ O.valuation (exists_section_derivative_matrix D w) := by
  classical
  have uniformizer_ne_zero_1 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  choose a e he using fun l => exists_uniformizer_zpow_mul_unit_1 O hπ (hu l)
  let ε : Fin n → K := fun l => ((e l : O) : K)
  have hε0 : ∀ l, ε l ≠ 0 := fun l h => (e l).ne_zero (Subtype.ext h)
  have h_loc_9653 : ∀ l, O.valuation (ε l) = 1 := fun l => O.valuation_unit (e l)
  let r : Fin n → Fin n → K := fun l j => D j (ε l) / ε l
  let p : Fin n → K := fun j => D j (π : K) / π
  let c : Fin n → K := fun l => (a l : K)
  have hrows : (fun i j => D j (u i) / u i : Fin n → Fin n → K) = r + fun l => c l • p := by
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he i, log_deriv_mul (D j) (zpow_ne_zero _ uniformizer_ne_zero_1) (hε0 i), log_deriv_zpow (D j) uniformizer_ne_zero_1]
    simp only [r, p, c]
    ring
  let w : Finset (Fin n) → Fin n → K := fun s l => if l ∈ s then ε l else π
  have hw : ∀ s l, w s l ∈ O := by
    intro s l
    by_cases h : l ∈ s
    · simp [w, h, ε]
    · simp [w, h]
  have h_loc_8482 : ∀ s, compact_chart_density_gluing D (w s) = Matrix.det (Matrix.of (s.piecewise r fun _ => p)) := by
    intro s
    have h : (fun i j => D j (w s i) / w s i : Fin n → Fin n → K) = s.piecewise r fun _ => p := by
      funext i j
      by_cases h : i ∈ s
      · simp [w, h, r, Finset.piecewise]
      · simp [w, h, p, Finset.piecewise]
    exact congrArg (fun f => Matrix.det (Matrix.of f)) h
  have h_loc_5629 : ∀ s : Finset (Fin n), O.valuation (π : K) *
      O.valuation (Matrix.det (Matrix.of (s.piecewise r fun l => c l • p))) ≤ O.valuation (exists_section_derivative_matrix D (w s)) := by
    intro s
    by_cases h2 : ∃ l₁ l₂, l₁ ≠ l₂ ∧ l₁ ∉ s ∧ l₂ ∉ s
    · obtain ⟨l₁, l₂, h12, h1, h2'⟩ := h2
      have hr1 : Matrix.of (s.piecewise r fun l => c l • p) l₁ = c l₁ • p := by
        funext j
        simp [Finset.piecewise, h1]
      have rea_104 : Matrix.of (s.piecewise r fun l => c l • p) l₂ = c l₂ • p := by
        funext j
        simp [Finset.piecewise, h2']
      rw [det_eq_zero_of_proportional_rows h12 hr1 rea_104, map_zero, mul_zero]
      exact zero_le
    · push Not at h2
      by_cases hs : ∀ l, l ∈ s
      · have hM : Matrix.of (s.piecewise r fun l => c l • p) = Matrix.of fun l j => D j (ε l) / ε l := by
          ext l j
          simp [Finset.piecewise, hs l, r]
        have hws : w s = ε := by
          funext l
          simp [w, hs l]
        rw [hM, hws]
        change O.valuation (π : K) * O.valuation (compact_chart_density_gluing D ε) ≤ _
        rw [valuation_chart_eq_derivative_matrix O D h_loc_9653]
        exact mul_le_of_le_one_left' (O.valuation_le_one π)
      · push Not at hs
        obtain ⟨l₀, hl₀⟩ := hs
        have combine_arithmetic_bounds : ∀ l, l ≠ l₀ → l ∈ s := fun l hl => h2 l₀ l (Ne.symm hl) hl₀
        have hM : Matrix.of (s.piecewise r fun l => c l • p) =
            (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ (c l₀ • p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Finset.piecewise, combine_arithmetic_bounds l hl, Matrix.updateRow_ne hl]
        have hN : (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ p =
            Matrix.of (s.piecewise r fun _ => p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Matrix.updateRow_ne hl]
        rw [hM, Matrix.det_updateRow_smul, hN, ← h_loc_8482 s, log_derivative_eq_derivative_mul_inv_prod]
        have height_bound_prod : ∏ l, w s l = (π : K) * ∏ l ∈ Finset.univ.erase l₀, ε l := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
          congr 1
          · simp [w, hl₀]
          · exact Finset.prod_congr rfl fun l hl => by simp [w, combine_arithmetic_bounds l (Finset.ne_of_mem_erase hl)]
        have hv1 : O.valuation (∏ l ∈ Finset.univ.erase l₀, ε l) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun l _ => h_loc_9653 l
        have hc : O.valuation (c l₀) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O (a l₀))
        have h_ne_zero_271 : O.valuation (π : K) ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
        rw [height_bound_prod, map_mul, map_mul, map_inv₀, map_mul, hv1, mul_one, mul_left_comm,
          mul_left_comm (O.valuation (π : K)), mul_inv_cancel₀ h_ne_zero_271, mul_one]
        exact mul_le_of_le_one_left' hc
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => O.valuation (exists_section_derivative_matrix D (w s)))
    Finset.univ_nonempty
  refine ⟨w s₀, hw s₀, ?_⟩
  have hsum : compact_chart_density_gluing D u = ∑ s : Finset (Fin n), Matrix.det (Matrix.of (s.piecewise r fun l => c l • p)) := by
    rw [compact_chart_density_gluing, show (Matrix.of fun i j => D j (u i) / u i) = Matrix.of (r + fun l => c l • p) from
      congrArg Matrix.of hrows]
    exact Matrix.detRowAlternating.map_add_univ r _
  rw [← map_mul, hsum, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun s _ => ?_
  rw [map_mul]
  exact (h_loc_5629 s).trans (hs₀ s (Finset.mem_univ s))

end idempotent_transform_condition

end w_arith.ValuedPolynomialExtensions
