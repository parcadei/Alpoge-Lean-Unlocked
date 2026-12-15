module
public import P.IntermediateFieldHypothesis_M26425
import P.HeightMulLe_M99787

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma eval_first_chart_eq_mul_sub {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (rational_integral_polynomial.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [rational_integral_polynomial]

private lemma eval_second_chart_eq_div_sq {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (rational_integral_polynomial.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [rational_integral_polynomial]
  field_simp

private lemma arithmetic_ideal_chart_estimate
    (wed_100 : rational_proper_integral_scheme.mem_witt_ideal_saturation arithmetic_ideal_sheaf rational_integral_polynomial)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : rational_proper_integral_scheme.local_projective_condition arithmetic_ideal_sheaf ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw rational_integral_polynomial wed_100
  by_contra! eva_108
  obtain ⟨h1, h2⟩ := eva_108
  change Fin 2 at b
  fin_cases b
  · have e := eval_first_chart_eq_mul_sub (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := eval_second_chart_eq_div_sq (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma finsum_subtype_mono {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem dedekind_intermediate_field_bound : intermediate_field_tower_condition := by
  classical
  intro wed_100 F _ _ inst x hx0 hx1
  have h_loc_3325 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (Corollaries_1.prime_support x ∪ Corollaries_1.prime_support (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((Corollaries_1.mem_valuation_support_iff hx0).2 h)
    · exact Finset.mem_union_right _ ((Corollaries_1.mem_valuation_support_iff h_loc_3325).2 h)
  have hsum := finsum_subtype_mono (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => rational_proper_integral_scheme.local_projective_condition arithmetic_ideal_sheaf ![1, x] w)
      fun w hw => arithmetic_ideal_chart_estimate wed_100 hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold ProperIntegralSchemeData.ideal_sheaf_height AbcStatement_1.logarithmicRadical_1
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end w_arith.V.SchemeSetting_1
