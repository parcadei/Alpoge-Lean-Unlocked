module
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]

theorem riemann_roch_identity {D : Isr_100 k L} (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ D.degree) :
    (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := exists_prescribed_valuation_values (k := k) (F := L)
  have hc := hW.iff_exists_bounded_block_data
  have h_loc_7224 : lie_residual_commutes (W - D) = 0 := by
    rw [lie_residual_commutes, space_eq_bot_of_negative_degree (by rw [map_sub, hc.finrank_adjoin_le_card_of_galois_labels.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [Mie_100 k L] in
theorem derivation_regular_at.local_factor_congruence {A : Isr_100 k L} {s : L} {P : PadicComplexValuation k L} (h : derivation_regular_at A s P) : s ≠ 0 := by
  rintro rfl
  unfold derivation_regular_at at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [Mie_100 k L] in
theorem regular_at_iff_order_eq {A : Isr_100 k L} {s : L} (hs : s ≠ 0) {P : PadicComplexValuation k L} :
    derivation_regular_at A s P ↔ P.valuation_pow_degree_le_of_total_degree_le s = -A P := by
  rw [derivation_regular_at, P.valuation_eq_exp_neg_valuation_exponent hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem regular_at_iff_not_mem_theta {A : Isr_100 k L} {s : L} (hs : s ∈ galois_double_theta_translate A) {P : PadicComplexValuation k L} :
    derivation_regular_at A s P ↔ s ∉ galois_double_theta_translate (A - field_range_le_of_ratios_generate P) :=
  ⟨not_mem_of_exact_valuation, valuation_eq_exp_divisor hs⟩

omit [IsAlgClosed k] [Mie_100 k L] in
theorem derivation_regular_at.mul {A B : Isr_100 k L} {s t : L} {P : PadicComplexValuation k L} (h : derivation_regular_at A s P) (h' : derivation_regular_at B t P) :
    derivation_regular_at (A + B) (s * t) P := by
  unfold derivation_regular_at at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem derivation_regular_at.pow {A : Isr_100 k L} {s : L} {P : PadicComplexValuation k L} (h : derivation_regular_at A s P) (m : ℕ) :
    derivation_regular_at ((m : ℤ) • A) (s ^ m) P := by
  unfold derivation_regular_at at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem exists_exceptional_set_card_le_degree {A : Isr_100 k L} {s : L} (hs : s ∈ galois_double_theta_translate A) (h0 : s ≠ 0) :
    ∃ Z : Finset (PadicComplexValuation k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬derivation_regular_at A s P := by
  have hE := Finsupp.le_def.1 ((mem_divisor_space_iff_1 h0).1 hs)
  refine ⟨(exists_monic_division_degree_bound k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← total_degree_pderiv_le_4 (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, regular_at_iff_order_eq h0, Finsupp.add_apply, local_order_eq_valuation_exponent]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem divisor_degree_estimate {D D₁ D₂ : Isr_100 k L} {s s' : L} (hs : s ∈ galois_double_theta_translate D₁) (hs' : s' ∈ galois_double_theta_translate D₂)
    (h0 : s ≠ 0) (h_loc_23187 : s' ≠ 0) (hme_109 : ∀ P, derivation_regular_at D₁ s P ∨ derivation_regular_at D₂ s' P)
    (hD : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    galois_double_theta_translate D = (galois_double_theta_translate (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (galois_double_theta_translate (D - D₂)).map (LinearMap.mulLeft k s') := by
  have exists_weighted_homogeneous_monic_relation {E : Isr_100 k L} {t : L} (ht : t ∈ galois_double_theta_translate E) (exc_101 : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => exc_101 (by simpa [space_eq_bot_of_negative_degree h] using ht)
  have hle {E : Isr_100 k L} {t : L} (ht : t ∈ galois_double_theta_translate E) : (galois_double_theta_translate (D - E)).map (LinearMap.mulLeft k t) ≤ galois_double_theta_translate D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using mul_mem_divisor_space_add ht hf
  have hrank {E : Isr_100 k L} {t : L} (exc_101 : t ≠ 0) :
      finrank k ((galois_double_theta_translate (D - E)).map (LinearMap.mulLeft k t)) = has_bounded_polynomial_representation.V.lie_residual_commutes (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ exc_101) _).finrank_eq.symm
  have hinf : (galois_double_theta_translate (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (galois_double_theta_translate (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (galois_double_theta_translate (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 h_loc_23187, mul_comm, hx, mul_comm]
    refine ⟨f' / s, mem_divisor_space_iff.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases hme_109 P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_divisor_space_iff.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_divisor_space_iff.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((galois_double_theta_translate (D - D₁)).map (LinearMap.mulLeft k s))
    ((galois_double_theta_translate (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank h_loc_23187] at hsup
  have d₁ := exists_weighted_homogeneous_monic_relation hs h0
  have d₂ := exists_weighted_homogeneous_monic_relation hs' h_loc_23187
  have e := riemann_roch_identity hD
  simp only [map_sub] at hD
  have e₁ := riemann_roch_identity (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := riemann_roch_identity (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := riemann_roch_identity (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change has_bounded_polynomial_representation.V.lie_residual_commutes D ≤ _
  change _ ≤ has_bounded_polynomial_representation.V.lie_residual_commutes _ at hi
  omega

end w_arith.scalar_extension_condition_1
