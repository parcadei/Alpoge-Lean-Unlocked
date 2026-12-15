import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem inverse_order_eq_max_neg (hC : Bou_101) (P : Place_1 k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.finrank_le_sum_local_contributions 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.valuation_pow_degree_le_of_total_degree_le g⁻¹ else 0) = max 0 (-P.valuation_pow_degree_le_of_total_degree_le g) := by
  have hi : P.valuation_pow_degree_le_of_total_degree_le g⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le g := P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.valuation_pow_degree_le_of_total_degree_le g) 0 with h | h | h
  · have h1 : P.finrank_le_sum_local_contributions 1 g⁻¹ := (P.filtration_iff_le_valuation hg').2 (by omega)
    have h0 : P.finrank_le_sum_local_contributions 0 g⁻¹ := P.place_order_antitone (by norm_num) h1
    have wed_100 : P.val g⁻¹ = 0 := (P.place_val_eq_zero_iff hC h0).2 h1
    simp only [wed_100, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.finrank_le_sum_local_contributions 0 g⁻¹ := by rw [P.filtration_iff_le_valuation hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem divisor_degree_eq_sum_pole_orders_1 (hC : Bou_101) {g : F} (hg : g ≠ 0) :
    (hol_100 k g).divisor_degree_1 = ∑ᶠ P : Place_1 k F, max 0 (-P.valuation_pow_degree_le_of_total_degree_le g) := by
  unfold CartierDivisor.divisor_degree_1 Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (hol_100 k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem finite_support_pole_order (hC : Bou_101) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : Place_1 k F => max 0 (-P.valuation_pow_degree_le_of_total_degree_le g)).Finite := by
  refine (hC.algebraic_relation k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem finsum_sigma_fintype {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem inverse_order_valued_subfield_condition : valued_subfield_condition_14 := by
  intro hC hG hK h_loc_6384 L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have differential_eq : ∀ (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z → w z = 1 ∧ IntegralValuationPresentation b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        IntegralValuationPresentation b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have h_loc_17349 : ∀ i, IntegralValuationPresentation b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have bounded_field_representation_one : ∀ i, V.v i f = 1 := fun i => (differential_eq _ _ (h_loc_17349 i)).1
  obtain ⟨i0⟩ := S.pos
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    have := (differential_eq _ _ (h_loc_17349 i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : is_valid_search_procedure b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (differential_eq w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (differential_eq w f h).2.1
  have h_loc_456 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, bounded_field_representation_one i, inv_one]
  have key := h_loc_6384 L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist h_loc_456
  have hL : ∑ᶠ (x : Place_1 Ω F) (_ : x.finrank_le_sum_local_contributions 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.valuation_pow_degree_le_of_total_degree_le f⁻¹ =
      ∑ᶠ x : Place_1 Ω F, max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact inverse_order_eq_max_neg hC x eq_zero_of_rat_mul_integral (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have h_loc_10644 : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (bounded_field_representation_one i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.ad_mul_vec_eq_zero_map i f (le_of_eq (bounded_field_representation_one i))).1 h
    rw [bounded_field_representation_one i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.monodromy_comparison_condition) (_ : V.EquivariantDomainMap f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.monodromy_comparison_condition, max 0 (-β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold ResidueValuationFamily.EquivariantDomainMap ResidueValuationFamily.ev
    rw [h_loc_10644 β.1]
    exact inverse_order_eq_max_neg hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [divisor_degree_eq_sum_pole_orders_1 hC eq_zero_of_rat_mul_integral, ← hL, key, hR,
    finsum_sigma_fintype _ fun i => finite_support_pole_order hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (divisor_degree_eq_sum_pole_orders_1 hC (hg0 i)).symm

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
