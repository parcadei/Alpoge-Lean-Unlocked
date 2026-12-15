module

public import P.RootCorootAxioms_M53093
public import P.ExistsQuarticDuplicationMatrix_M89967
import P.BoundedLabelSelection_M12642

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open dedekind_bound_1

def matrix_witness_selector {RationalMatrixFamilyBounds FiniteComparisonData fin_200 iterated_ratio_closure EvenHeightInequalities : Type} [Fintype FiniteComparisonData] [Fintype fin_200] {l : ℕ} (E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData)
    (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (v : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  (∀ o, ∃! s : fin_200 × EvenHeightInequalities, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : fin_200 × EvenHeightInequalities, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : FiniteComparisonData → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (separating_coordinates_smul j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def weighted_family_map {RationalMatrixFamilyBounds FiniteComparisonData fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F) (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F)
    (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (y : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × (relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit))) : F :=
  y.2.elim (separating_coordinates_smul y.1) fun z => z.2.elim (extension_set_of_finset ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (bounded_weighted_family_estimate (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      algebraic_independent_of_adjoin_eq_top (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def finite_lattice_configuration (P : IndexedFrame) (k σ₁ nR coordinate_not_mem G q₀ u : ℕ) (linear_independence_field_intersection : Bool → ℕ) {RationalMatrixFamilyBounds iterated_ratio_closure EvenHeightInequalities : Type} [Fintype RationalMatrixFamilyBounds] [Fintype EvenHeightInequalities] {l : ℕ}
    (E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData) (f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  ∃ (R FiniteComparisonData : Type) (_ : Fintype R) (_ : Fintype FiniteComparisonData) (scaled_pair_sum : R → Option (ℕ × Bool)) (V : (R → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData),
    finite_matrix_family_condition P k f scaled_pair_sum V ∧ card R ≤ nR ∧ card FiniteComparisonData ≤ nR ∧
    ∀ (exi_138 : Bool) (fin_200 relation_witness_compatible CompatibleLevelOperators : Type) [Fintype fin_200] [Fintype relation_witness_compatible] [Fintype CompatibleLevelOperators] (extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F))
      (bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)) (N q σ : ℕ), extension_set_of_finset none = 0 → bounded_weighted_family_estimate none = 0 → linear_independence_field_intersection exi_138 ≤ card fin_200 → card fin_200 * u ≤ N →
      q₀ + card relation_witness_compatible + card CompatibleLevelOperators + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (separating_coordinates_smul : (R → F) → fin_200 → iterated_ratio_closure → F) (tg : (R → F) → fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)),
        Mie_100 (N * q ^ 1020) (fun κ => weighted_family_map extension_set_of_finset bounded_weighted_family_estimate (separating_coordinates_smul κ) (tg κ)) ∧
        (∀ κ, Num_100 σ₁ scaled_pair_sum κ → G * #{s : fin_200 × EvenHeightInequalities | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ coordinate_not_mem) ∧
        ∀ κ, exi_138 = true ∨ Num_100 σ₁ scaled_pair_sum κ → matrix_witness_selector E (separating_coordinates_smul κ) (tg κ) (V κ)

private def comparison_assignment {RationalMatrixFamilyBounds FiniteComparisonData relation_witness_compatible CompatibleLevelOperators : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F)
    (o : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) : relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit → F :=
  Sum.elim (extension_set_of_finset (o.bind Sum.getLeft?)) (Sum.elim (bounded_weighted_family_estimate ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    algebraic_independent_of_adjoin_eq_top ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma extension_none_eq_zero {RationalMatrixFamilyBounds FiniteComparisonData relation_witness_compatible CompatibleLevelOperators : Type} {extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F} {bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F}
    (hL : extension_set_of_finset none = 0) (hw : bounded_weighted_family_estimate none = 0) : comparison_assignment extension_set_of_finset bounded_weighted_family_estimate none = 0 := by
  ext (k | k | k) <;> simp [comparison_assignment, hL, hw]

private lemma finite_choice_compatibility {RationalMatrixFamilyBounds FiniteComparisonData fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F)
    (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) :
    weighted_family_map extension_set_of_finset bounded_weighted_family_estimate separating_coordinates_smul tg = fun y => y.2.elim (separating_coordinates_smul y.1) fun z => comparison_assignment extension_set_of_finset bounded_weighted_family_estimate (tg y.1 z.1) z.2 := rfl

private lemma evaluation_scheme_encoding {l a analytic_growth_bound_of_local_estimates J M γ : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1))
    {cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C RationalMatrixFamilyBounds FiniteComparisonData fin_200 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype FiniteComparisonData] [Fintype fin_200]
    {st : X → Λ → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))} {op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData}
    (h : SeparatedPrimeScales.finite_matrix_bounds γ st op fin_200 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (pri_108 : ∀ v c, op v c = 1 ∨ 𝓜.EtaleSolution Λ (op v c)) (combine_arithmetic_bounds : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (polynomial_growth_of_matrix_bounds : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (wed_100 : ∀ x, v x = ∑ y : FiniteComparisonData → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, SeparatedPrimeScales.lattice_pair_height_evaluation st op (Sum.elim x fun t => y t.1) v) :
    matrix_witness_selector (uniform_transport_condition e cd J M γ) (SeparatedPrimeScales.minimal_pole_value (fin_200 := fin_200) e cd γ st op cl) (SeparatedPrimeScales.lookup_entry γ st op) v := by
  refine ⟨fun o => SeparatedPrimeScales.exists_lookup_pair h (combine_arithmetic_bounds o), fun t => (polynomial_growth_of_matrix_bounds t).imp
    (fun ht b => SeparatedPrimeScales.exists_lookup_pair h (ht b)) fun ht b => (SeparatedPrimeScales.forall_lookup_entry_ne_iff h _).2 (ht b), fun x => ?_⟩
  simp only [wed_100, SeparatedPrimeScales.forall_lookup_entry_ne_iff h, SeparatedPrimeScales.transport_product_bound e cd h hl hc h0 hγ pri_108]

private lemma finite_state_count_bound {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C RationalMatrixFamilyBounds FiniteComparisonData : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype RationalMatrixFamilyBounds] {st : X → Λ → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData))} {op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData}
    (hX : 2 ^ I * card X ≤ a * n) (combine_arithmetic_bounds : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + common_zero_iff_of_span_eq (SeparatedPrimeScales.signed_incidence st op v true)) + common_zero_iff_of_span_eq (SeparatedPrimeScales.signed_incidence st op v false)) ≤ a * (I + 2) * n + γ * card RationalMatrixFamilyBounds := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have curve_point_vanishing_of_fiber_hypotheses := Nat.mul_le_mul_left γ (SeparatedPrimeScales.card_successful_transitions_le combine_arithmetic_bounds)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, SeparatedPrimeScales.sum_false_incidence, SeparatedPrimeScales.sum_true_incidence]
  nlinarith

private lemma scaled_product_le_of_bounds {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem finite_evaluation_bound {l a a' analytic_growth_bound_of_local_estimates I n₀ k σ₁ J M γ : ℕ} {𝓜 : FiniteEvaluationScheme l} {P : IndexedFrame} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a' + 1))
    {cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {RationalMatrixFamilyBounds : Type} [Fintype RationalMatrixFamilyBounds]
    {f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData} (h : height_family_compatibility 𝓜 P k σ₁ a I n₀ f) (blo_104 : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (linear_independence_field_intersection : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card RationalMatrixFamilyBounds) ≤ linear_independence_field_intersection false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ linear_independence_field_intersection true * 2 ^ M) :
    finite_lattice_configuration P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + analytic_growth_bound_of_local_estimates + (a' + 1) * (l + J)) (2 ^ M) linear_independence_field_intersection
      (uniform_transport_condition e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, FiniteComparisonData, iR, _, _, _, h_arg_13785, st, op, scaled_pair_sum, V, h_loc_15886, hR, h_le_1198, hX, hΛ, hC, hst, pri_108, h_loc_14065, hlo_168, combine_arithmetic_bounds,
    polynomial_growth_of_matrix_bounds, hV⟩ := h
  refine ⟨R, FiniteComparisonData, iR, h_arg_13785, scaled_pair_sum, V, h_loc_15886, hR, h_le_1198, ?_⟩
  intro exi_138 fin_200 relation_witness_compatible CompatibleLevelOperators _ _ _ extension_set_of_finset bounded_weighted_family_estimate N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have h_loc_17516 : 2 ^ J = 2 ^ (a * I) * 2 := by rw [blo_104, pow_succ]
  have h_loc_4349 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := exists_option_function_embedding (A := Λ) (K := Fin J) (by simp; omega)
  have h_le_8708 : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have h_loc_22134 : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans h_le_8708
  have h_loc_4845 := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have h_loc_23764 : ∀ κ, exi_138 = true ∨ Num_100 σ₁ scaled_pair_sum κ → SeparatedPrimeScales.finite_matrix_bounds γ (st · · κ) (op · · κ) fin_200 J M := fun κ hκ => by
    refine SeparatedPrimeScales.finite_transport_of_card_bounds hγ h1 (by simp; omega) (le_trans ?_ h_loc_4845)
    cases exi_138
    · obtain ⟨g1, g2⟩ := hlo_168 κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (finite_state_count_bound (st := (st · · κ)) (op := (op · · κ)) hG hX (combine_arithmetic_bounds κ) g1
        (by convert g2))).trans h2
    · have c1 := SeparatedPrimeScales.sum_incidence_le (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (linear_independence_field_intersection true) _ γ ▸ scaled_product_le_of_bounds h_loc_22134 h3)
  have h_le_5481 : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases exi_138
    · refine Nat.le_of_mul_le_mul_left (h_le_8708.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine h_loc_22134.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => SeparatedPrimeScales.minimal_pole_value e cd γ (st · · κ) (op · · κ) cl, fun κ => SeparatedPrimeScales.lookup_entry γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [finite_choice_compatibility]
    exact SeparatedPrimeScales.label_encoding_separation e cd hst pri_108 blo_104 hΛ hC cl (extension_none_eq_zero hL hw) hγ h1 hN h_le_5481 (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hlo_168 κ hκ).2
    convert SeparatedPrimeScales.card_lookup_le (h_loc_23764 κ (.inr hκ)) Sum.inr
  · exact evaluation_scheme_encoding e hc h0 hγ (h_loc_23764 κ hκ) hl (h_loc_14065 · · κ) (combine_arithmetic_bounds κ) (polynomial_growth_of_matrix_bounds κ) (hV κ)

end
end Ari_102.PolynomialEliminationData
