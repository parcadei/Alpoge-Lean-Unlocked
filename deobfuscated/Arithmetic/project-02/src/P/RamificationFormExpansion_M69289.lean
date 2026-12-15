import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace exists_valued_intermediate_field

variable {K F σ : Type} [Field K] [Field F] [Algebra F K] [Fintype σ]

def gram_form_eq_quadratic_of_sum (h : σ →₀ F) : MvPolynomial σ F := ∑ j, monomial (Finsupp.single j 1) (h j)

theorem binary_form_is_homogeneous (h : σ →₀ F) : (gram_form_eq_quadratic_of_sum h).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (by simp)

theorem coeff_supported_on_range (h : σ →₀ F) (i : σ) : (gram_form_eq_quadratic_of_sum h).coeff (Finsupp.single i 1) = h i := by
  classical
  simp [gram_form_eq_quadratic_of_sum, coeff_monomial, Finsupp.single_left_inj]

theorem degree_linear_form_le (o : valuation_index_type σ) {i : σ} {h : σ →₀ F} (hh : ∀ j, index_precedes o i j → h j = 0) :
    o.degree (gram_form_eq_quadratic_of_sum h) ≼[o] Finsupp.single i 1 := by
  classical
  rw [MonomialOrder.degree_le_iff]
  intro c hc
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (support_sum hc)
  have hj' := support_monomial_subset hj
  rw [Finset.mem_singleton] at hj'
  subst hj'
  by_contra hl
  have h0 : h j = 0 := hh j (lt_of_not_ge hl)
  simp [h0] at hj

theorem ramification_form_expansion {W : Type} [AddCommGroup W] [Module K W] (e : Basis σ K W) (h : σ →₀ F) :
    map (algebraMap F K) (gram_form_eq_quadratic_of_sum h) = polynomial_expression_bound_map_of_monomials e (h.sum fun j a => algebraMap F K a • e j) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [map_sum, gram_form_eq_quadratic_of_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, polynomial_expression_bound_map_of_monomials, Basis.constr_basis, map_monomial, smul_eq_C_mul, X, C_mul_monomial, mul_one]

def Q (o : valuation_index_type σ) (A : Set (MvPolynomial σ K)) (P : ValuationSubring K → Prop)
    (γ : ∀ V : ValuationSubring K, V.ValueGroup) (T : σ → Finset F) (α : σ →₀ ℕ) : Prop :=
  ∀ s ∈ ∏ i, T i ^ α i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous α.degree ∧ o.degree φ ≼[o] α ∧
    φ.coeff α = s ∧ ∀ V, P V → map (algebraMap F K) φ ∈ pow_mul_mem_of_span_mul_le V (γ V ^ α.degree) (A ^ α.degree)

variable {o : valuation_index_type σ} {A : Set (MvPolynomial σ K)} {P : ValuationSubring K → Prop}
  {γ : ∀ V : ValuationSubring K, V.ValueGroup} {T : σ → Finset F}

theorem valuation_condition_zero : Q o A P γ T 0 := by
  intro s hs
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    Finset.mem_one] at hs
  subst hs
  refine ⟨1, by simpa using isHomogeneous_one σ F, by simp, by simp, fun V _ => ?_⟩
  simpa using mem_unit_valuation_span (V := V) (G := (1 : Set (MvPolynomial σ K))) (Set.mem_one.mpr rfl)

theorem multiindex_condition_add {α β : σ →₀ ℕ} (hα : Q o A P γ T α) (hβ : Q o A P γ T β) : Q o A P γ T (α + β) := by
  intro s hs
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
  obtain ⟨φ, h1, d1, c1, m1⟩ := hα a ha
  obtain ⟨ψ, h2, d2, c2, dot_product_singleton_words⟩ := hβ b hb
  refine ⟨φ * ψ, by rw [map_add]; exact h1.mul h2, ?_, ?_, fun V hV => ?_⟩
  · refine le_trans o.degree_mul_le ?_
    rw [map_add, map_add]
    exact add_le_add d1 d2
  · rw [o.coeff_mul_of_add_of_degree_le d1 d2, c1, c2]
  · rw [map_mul, map_add, pow_add, pow_add]
    exact mul_mem_homogeneous_relation (m1 V hV) (dot_product_singleton_words V hV)

theorem homogeneous_relation_single
    (hT : ∀ i, ∀ b ∈ T i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, P V → map (algebraMap F K) φ ∈ pow_mul_mem_of_span_mul_le V (γ V) A) (i : σ) :
    Q o A P γ T (Finsupp.single i 1) := by
  classical
  intro s hs
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj])] at hs
  simp only [Finsupp.single_eq_same, pow_one] at hs
  obtain ⟨φ, h1, d1, c1, m1⟩ := hT i s hs
  refine ⟨φ, by simpa using h1, d1, c1, fun V hV => ?_⟩
  simpa using m1 V hV

theorem homogeneous_relation_multiindex
    (hT : ∀ i, ∀ b ∈ T i, ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, P V → map (algebraMap F K) φ ∈ pow_mul_mem_of_span_mul_le V (γ V) A) (α : σ →₀ ℕ) : Q o A P γ T α := by
  induction α using Finsupp.induction_linear with
  | zero => exact valuation_condition_zero
  | add f g hf hg => exact multiindex_condition_add hf hg
  | single i n =>
    induction n with
    | zero => simpa using (valuation_condition_zero : Q o A P γ T 0)
    | succ n ih => rw [Finsupp.single_add]; exact multiindex_condition_add ih (homogeneous_relation_single hT i)

end exists_valued_intermediate_field

theorem exists_valued_intermediate_field : valued_intermediate_field_existence := by
  intro L Ω K _ _ _ _ _ t x _ hx F _ _ _ _ _ W σ _ _ _ o G e M _ E H hH S₀ h_loc_5334 m I hI α hα s hs
  have := hx.closed
  obtain ⟨s0, hs0, p, hp, rfl⟩ := Finset.mem_mul.mp hs
  have hT : ∀ i, ∀ b ∈ (H i).image (· i), ∃ φ : MvPolynomial σ F, φ.IsHomogeneous 1 ∧
      o.degree φ ≼[o] Finsupp.single i 1 ∧ φ.coeff (Finsupp.single i 1) = b ∧
      ∀ V, Over L Ω V → map (algebraMap F K) φ ∈ pow_mul_mem_of_span_mul_le V (hom_100 E V) (polynomial_expression_bound_map_of_monomials e '' (G : Set W)) := by
    intro i b hb
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h0, h1⟩ := (hH i).1 h hh
    refine ⟨exists_valued_intermediate_field.gram_form_eq_quadratic_of_sum h, exists_valued_intermediate_field.binary_form_is_homogeneous h, exists_valued_intermediate_field.degree_linear_form_le o h0,
      exists_valued_intermediate_field.coeff_supported_on_range h i, fun V hV => ?_⟩
    rw [exists_valued_intermediate_field.ramification_form_expansion e]
    exact variable_pow_eq_sum_iff_map _ (h1 V hV)
  obtain ⟨φ, h1, d1, c1, m1⟩ := exists_valued_intermediate_field.homogeneous_relation_multiindex (A := polynomial_expression_bound_map_of_monomials e '' (G : Set W)) hT α p hp
  have hm : α.degree = m := by rw [Finsupp.degree_eq_sum]; exact (hI α hα).1
  have hd : o.degree (C s0 * φ) ≼[o] α := by
    refine le_trans o.degree_mul_le ?_
    rw [o.degree_C, zero_add]
    exact d1
  refine ⟨C s0 * φ, fun V hV => ⟨fun β hβ => ?_, ?_⟩, fun β hβ => ?_, by rw [coeff_C_mul, c1]⟩
  · have hβ' : β ≼[o] α := le_trans (o.le_degree hβ) hd
    have hs : ∑ i, β i = m := by
      rw [← hm, ← Finsupp.degree_eq_sum]
      have := (isHomogeneous_C σ s0).mul h1 (mem_support_iff.mp hβ)
      simpa [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum] using this
    rcases hβ'.lt_or_eq with hl | he
    · exact (hI α hα).2 β hs hl
    · rw [o.toSyn.injective he]; exact hα
  · change MvPolynomial.map (algebraMap F K) (C s0 * φ) ∈ pow_mul_mem_of_span_mul_le V _ _
    rw [map_mul, map_C, C_mul', ← hm]
    refine smul_mem_series_bound _ ?_ (m1 V hV)
    rw [vanishing_bound_add, vanishing_bound_nsmul]
    exact mul_le_mul' (matrix_lift_vanishing_bound h_loc_5334 V hs0) le_rfl
  · by_contra hc
    exact not_le.mpr hβ (le_trans (o.le_degree (mem_support_iff.mpr hc)) hd)

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
