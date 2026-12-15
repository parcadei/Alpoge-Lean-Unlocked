import P.HomCongruenceOfTraceNondegenerate_M05927
import P.LevelLeOfParameterSubset_M89751
import P.IterateLeSizeAddMul_M13088
import P.ResidueCongrMul_M48751
import P.BoundedOfVariableOrConstant_M12412
import P.RegularNonzeroOfNonempty_M51497

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness
open w_arith.MonotoneChainCompleteness.local_valuation_condition_7 w_arith.LogarithmicHeights_1

namespace valuation_condition_of_modulus_approximation

theorem bounded_mul_variable_powers {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded_1 g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem quadratic_bound_of_le_1 {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem alg_size_of_bounded_data (hF : QuotientComplexityBound a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : Alg_102 g z κ) (hφ : Alg_102 g z φ) (hh : Alg_102 g z h) (hj : Alg_102 g z j) (h_le_170 : φ ≠ 0)
    (hj0 : j ≠ 0) : Alg_102 (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (quadratic_bound_of_le_1 a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 h2 hκ, NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 h2 hφ,
      NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 h2 hh, NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      bounded_mul_variable_powers _ _ (by omega),
      bounded_mul_variable_powers _ _ (by omega), ?_, ?_⟩
    · simp [h_le_170, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem algebraic_size_mul_pow (hF : QuotientComplexityBound a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : Alg_102 g z x)
    (hy : Alg_102 g z y) : Alg_102 (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (quadratic_bound_of_le_1 a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, bounded_mul_variable_powers _ _ hd, bounded_of_variable_or_constant g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem iterate_le_trace_presentation_size (g : ℕ) :
    (finrank_span_aeval_le (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (hom_congruence_of_trace_nondegenerate g) := by
  have h := iterated_growth_le_depth_size.iterate_le_size_add_mul (f := finrank_span_aeval_le (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => iterated_growth_le_depth_size.pow_log_succ_le_sq hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (iterated_growth_le_depth_size.add_two_le_size (2 * g + 1))
  refine le_trans (by omega) (h.trans (polynomial_size_bounds_mono_2 ?_))
  unfold hom_congruence_of_trace_nondegenerate
  nlinarith [Nat.zero_le g]

theorem derivation_jacobian_apply {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s)
    (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    der_108 aev_100 u = (pair_of_derivation_basis_1 𝒜 aev_100).der_117 u := by
  unfold der_108
  rw [← Matrix.det_transpose]
  rfl

end valuation_condition_of_modulus_approximation

open valuation_condition_of_modulus_approximation in
theorem number_field_valuation_estimate_15 : valuation_condition_of_modulus_approximation := by
  intro h_loc_13446 h_loc_18029 h_loc_5913 h_le_8086 g k _ _ V q s 𝒜 aev_100 K φ κ i Y W c h j h𝒜 hU has_deriv_at_radial_eval hK hφ hκ hYW hc hY hW h_loc_4860
  classical
  have hbound := iterate_le_trace_presentation_size g
  have t1 : SublatticeShiftAndTailConditions (g + 1) (finrank_span_aeval_le (g + 1)) := by
    have := h_loc_5913 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have h_loc_22593 := h_le_8086 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound h_loc_22593
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have denominator_mul_height_le_prod : IsTranscendenceBasis ℚ 𝒜.τ :=
    (h_loc_18029 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.local_ratio_and_ne_zero⟩
  have h_loc_15553 : admissible_pair_indices (g + 1) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) :=
    ⟨denominator_mul_height_le_prod, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have dimension_eq : QuotientComplexityBound (g + 1) (finrank_span_aeval_le (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ denominator_mul_height_le_prod (by omega)
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_loc_8506 : κ ≠ 0 := regular_nonzero_of_nonempty hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_loc_13446 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aev_100 K φ κ Y W c h j hU
    (𝒜.exists_derivation_test_family i) has_deriv_at_radial_eval hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O h_loc_20009 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have continuous_matrix_eq := t1.lev_100 x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', Alg_102 (finrank_span_aeval_le (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    alg_size_of_bounded_data dimension_eq (by omega) hκ.2 hφ (h_loc_4860 i').1 (h_loc_4860 l).2 h_le_170 hjl
  have analytic_polynomial_condition_of_special_linear : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_loc_8506 (mul_ne_zero h_le_170 hjl))) (pow_ne_zero _ hi₀)
  have hLog : jacobian_coordinate_condition (finrank_span_aeval_le (g + 1) x₀) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) c.den (𝒜.t i) b :=
    ⟨polynomial_reconstruction_bound h𝒜 (by omega) aev_100, derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval, by omega,
      fun l' => NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, analytic_polynomial_condition_of_special_linear⟩,
      fun O' h_loc_12522 h_loc_21919 => hO l hjl O' h_loc_12522 h_loc_21919⟩
  obtain ⟨u, i', ⟨hu, -⟩, wed_100⟩ := h_loc_22593 _ _ _ _ _ _ _ _ h_loc_15553 hLog O h_loc_20009
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, Alg_102 ((finrank_span_aeval_le (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have blo_104 : Alg_102 ((finrank_span_aeval_le (g + 1))^[N + 5] x₀) 𝒜.τ ((pair_of_derivation_basis_1 𝒜 aev_100).der_117 u) := by
    have := t1.derivation_basis_consequence h_loc_15553 (derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval) hu'
    rw [← Function.iterate_add_apply] at this
    exact NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (t1.maj_100 (by omega) le_rfl) this
  have hstart := t1.add_le_iterate_succ_of_le_iterate_2 (N + 5) x₀
  have pri_105 : Alg_102 ((finrank_span_aeval_le (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111
      (by simpa using t1.maj_100 (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have height_bound_prod := algebraic_size_mul_pow dimension_eq (d := c.den) (by omega) pri_105 blo_104
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → Alg_102 ((finrank_span_aeval_le (g + 1))^[m] x₀) 𝒜.τ f →
      Alg_102 (size (hom_congruence_of_trace_nondegenerate g)) 𝒜.τ f := fun hm hf =>
    NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 ((t1.maj_100 hm le_rfl).trans hbound) hf
  rw [← derivation_jacobian_apply 𝒜 aev_100 u] at blo_104 height_bound_prod wed_100
  have abv_100 : Alg_102 ((finrank_span_aeval_le (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * der_108 aev_100 u ^ c.den) :=
    NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.alg_111 (t1.apply_le_iterate_succ le_rfl) height_bound_prod
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) blo_104,
    hΦ (m := N + 6) (by omega) abv_100, wed_100⟩

end w_arith.NumberFieldNorms
