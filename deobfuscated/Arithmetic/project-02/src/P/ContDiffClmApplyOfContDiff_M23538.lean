import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V WithZero SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets
open scoped Classical

namespace FinsuppValuation_1
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem local_integrality_bound (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem con_101 (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem relative_derivation_frame_bound [IsAlgClosed K] [Mie_100 K L] {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L} {S : RelativeDifferentialPointData Φ d} {m : ℕ}
    {y : Fin m → PadicComplexValuation K L} (hy : Function.Injective y) (low : wit_100 S y) (d0 : d ≠ 0) {C : Isr_100 K L} (hC : frame_valuation_condition_1 d C)
    {n : ℕ} {η : L} (hη : η ∈ galois_double_theta_translate (n • (C + ∑ j, field_range_le_of_ratios_generate (y j)))) (P : PadicComplexValuation K L) :
    ∃ κ ≠ 0, DominatedFunctional S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, u0⟩ := P.uniformizer_spec
  have du := (valuation_derivative_uniformizer_1 d0 P mem_subfield_of_algebraic_sequence).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.valuation_eq_exp_neg_valuation_exponent du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, field_range_le_of_ratios_generate (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ com_109 hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 com_109)) _), hk, ← exp_nsmul]
    exact mem_divisor_space_iff.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end FinsuppValuation_1
open FinsuppValuation_1

theorem submodule_growth_of_graded_words (h : ValuativeSpanBounds) : FiniteSpanBounds.submodule_growth_condition := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨norm_bound_operator_action, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → cartier_image_condition V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : cartier_image_condition (exists_etale_factorization_1 W x) := rat _ fun a => (norm_bound_operator_action a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.arithmetic_polynomial_condition_38 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := exists_frame_of_nonzero_derivation d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.finite_span_condition_1 K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have h_ne_zero_397 : γ ≠ 0 := (lw _ hU sU).1.1
  have eval_sum_smul_basis : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (exists_etale_factorization_1 W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ exists_etale_factorization_1 W x := by
    refine h.finite_valuation_condition_28 K L W hW _ s _ norm_bound_operator_action sU ⟨x₀, m₀, transcendental_iff_not_mem_range.2 ?_⟩ (fun O o scheme_over_field => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := exists_coefficient_list O top o
      obtain ⟨κ, com_109, un, le⟩ := relative_derivation_frame_bound ap.2 low d0 hC hη P
      have eva_101 : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact con_101 O 16 com_109 ((hP _).2 le) ((local_integrality_bound O h_ne_zero_397 κ).2
        ((h.span_valuation_bound K L Φ d S O γ κ (lw O (rat O fun a _ => o a) scheme_over_field).1).1 (eva_101 ▸ un)))
    · exact con_101 V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((local_integrality_bound _ h_ne_zero_397 _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [AuxiliarySizeBounds, eval_sum_smul_basis, h.span_valuation_bound K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (local_integrality_bound _ (pow_ne_zero _ h_ne_zero_397) _).1 main

end w_arith.UniformTestBounds.FiniteSpanBounds
