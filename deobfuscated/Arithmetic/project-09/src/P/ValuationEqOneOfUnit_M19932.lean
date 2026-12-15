module
public import P.Sized_M15158

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem aeval_mem_of_integral_coeffs {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem unit_mem_of_valuation_eq_one {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem div_mul_pow_change_denominator {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (blo_104 : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem one_le_valuation_of_inv_mem {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem valuation_eq_one_of_unit_1 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (one_le_valuation_of_inv_mem O hc h')

theorem exists_nonzero_frame_jacobian (hF : analytic_frame_condition P m k u f) :
    ∃ I : Fin P.n → Fin t, P.der_117 (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem maximal_jacobian_comparison (hF : analytic_frame_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.der_117 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.der_117 (u ∘ I') ≠ 0 →
      P.der_117 (u ∘ I') / P.der_117 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.der_117 (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [div_mul_pow_change_denominator _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem frame_valuation_bound (hF : analytic_frame_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.der_117 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.der_117 (u ∘ I') ≠ 0 →
      P.der_117 (u ∘ I') / P.der_117 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.der_117 (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have wed_100 := hu ⟨j, valuation_eq_one_of_unit_1 O hj0 (aeval_mem_of_integral_coeffs O _ hb _) hj⟩
  by_cases szp_100 : ∀ l, I' l ∈ U
  · left
    rw [div_mul_pow_change_denominator _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' szp_100 hI') m)
  · push Not at szp_100
    obtain ⟨l, hl⟩ := szp_100
    exact Or.inr ⟨I' l, hl, unit_mem_of_valuation_eq_one O (wed_100 l)⟩

theorem frame_valuation_estimate (hF : analytic_frame_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.der_117 (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have wed_100 := hu ⟨j, valuation_eq_one_of_unit_1 O hj0 (aeval_mem_of_integral_coeffs O _ hb _) hj⟩
  by_cases szp_100 : ∀ l, I' l ∈ U
  · exact absurd (hU I' szp_100) hI'
  · push Not at szp_100
    obtain ⟨l, hl⟩ := szp_100
    exact ⟨I' l, hl, unit_mem_of_valuation_eq_one O (wed_100 l)⟩

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
