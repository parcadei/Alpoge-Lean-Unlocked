import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section h_arg_3615

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

def function_cartier_divisor (n : ℕ) (y : K) : CartierDivisor L K :=
  CartierDivisor.witt_vector_of_family fun P : Place_1 L K => -((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y))

theorem pole_multiple_eq_neg_min (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place_1 L K) :
    function_cartier_divisor n y P = -((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) := by
  unfold function_cartier_divisor
  refine CartierDivisor.divisor_of_function_apply _ ((hC.algebraic_relation L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem local_order_bound_of_polynomial (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ galois_double_theta_translate L (function_cartier_divisor n y) ↔ ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) q := by
  rw [hC.algebraic_extension_condition_1 L K]
  simp only [pole_multiple_eq_neg_min hC hy, neg_neg]

theorem divisor_support_subset_relation (hC : Bou_101) {y : K} (hy : y ≠ 0) :
    (hol_100 L y).support ⊆ (hC.algebraic_relation L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem degree_eq_mul_divisor_degree (hC : Bou_101) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (function_cartier_divisor n y : CartierDivisor L K).finrank_adjoin_le_card_of_galois_labels = n * (hol_100 L y).divisor_degree_1 := by
  have hE : (function_cartier_divisor n y : CartierDivisor L K).support ⊆ (hC.algebraic_relation L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, pole_multiple_eq_neg_min hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (divisor_support_subset_relation hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pole_multiple_eq_neg_min hC hy, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy]
  rcases le_total (P.valuation_pow_degree_le_of_total_degree_le y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem exists_pole_and_positive_degree (hC : Bou_101) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place_1 L K, Q.valuation_pow_degree_le_of_total_degree_le y < 0 ∧ 1 ≤ (hol_100 L y).divisor_degree_1 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := exists_of_prescribed_valuation hC hy
  have hQ' : Q.valuation_pow_degree_le_of_total_degree_le y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ (divisor_support_subset_relation hC hy0) _ (fun _ _ => by simp)]
  have h_loc_17510 : Q ∈ (hC.algebraic_relation L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(hol_100 L y Q)) := by
        rw [holomorphic_order_eq_valuation_exponent hC.algebraic_relation hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(hol_100 L y P))) (fun P _ => le_max_left _ _) h_loc_17510

theorem exists_place_approximation (hC : Bou_101) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place_1 L K)) (hT : ∀ P ∈ T, P.finrank_le_sum_local_contributions 0 y) (h : Place_1 L K → K) (hh : ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.finrank_le_sum_local_contributions 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place_1 L K, P.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y)) f := by
  obtain ⟨Q, hQ, -⟩ := exists_pole_and_positive_degree hC hy
  have h_loc_21966 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.finite_field_condition_14 L K T Q h (fun _ => 1) h_loc_21966
  refine ⟨f, (-(Q.valuation_pow_degree_le_of_total_degree_le f)).toNat, hf1, fun n hn P => ?_⟩
  have stable_subspace_of_commuting_span : (n : ℤ) * min 0 (P.valuation_pow_degree_le_of_total_degree_le y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.valuation_pow_degree_le_of_total_degree_le y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.valuation_pow_degree_le_of_total_degree_le y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.valuation_pow_degree_le_of_total_degree_le f)).toNat ≤ n := hn
      omega
  · by_cases h_le_7061 : P ∈ T
    · have h1 : P.finrank_le_sum_local_contributions 1 (f - h P) := hf1 P h_le_7061
      have h2 : P.finrank_le_sum_local_contributions 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.to_add_valuation_1 L K P 0 _ _ (P.place_order_antitone (by norm_num) h1) (hh P)
      exact P.place_order_antitone stable_subspace_of_commuting_span h2
    · exact P.place_order_antitone stable_subspace_of_commuting_span (hf2 P h_le_7061 hPQ)

theorem place_value_add_2 (hC : Bou_101) (P : Place_1 L K) {a a' : K} (ha : P.finrank_le_sum_local_contributions 0 a) (ha' : P.finrank_le_sum_local_contributions 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ha ha'

theorem place_value_smul (hC : Bou_101) (P : Place_1 L K) {a : K} (ha : P.finrank_le_sum_local_contributions 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition c) ha,
    P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]

end h_arg_3615

theorem intermediate_valuation_reduction : valued_subfield_axiom := by
  intro hC h_mem_1697 h_le_8086 hRK intermediate_field_matrix_2 hDE h_loc_13804 h_loc_9608
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.NormalLevelSubgroup b := hRK L Ω F b S V hb hV
  have hCK : V.IntegralValuationGenerator b f := intermediate_field_matrix_2 L Ω F b S V hb hV f hf
  have hgf : ∀ i, IntegralValuationPresentation b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((h_mem_1697 L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.pow_dvd_of_mem_sup_span i f).1 (hgf i)).2
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h
    exact hCK.valuation_section_criterion 0 (by simp [h])
  have hfi : is_valid_search_procedure b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((h_mem_1697 L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((h_mem_1697 L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have h_loc_8154 : V.IntegralValuationGenerator b f⁻¹ := intermediate_field_matrix_2 L Ω F b S V hb hV f⁻¹ hfi
  have h_loc_18471 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have h_mem_459 : ∀ β ∈ B, β.2.finrank_le_sum_local_contributions 0 (V.red β.1 f) ∧ (π β).2.finrank_le_sum_local_contributions 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := h_loc_9608 L S (fun i => V.red i f) B π hnc h_mem_459
  have hlo_102 : ∀ (n : ℕ) (a : F), a ∈ galois_double_theta_translate Ω (function_cartier_divisor n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions ((n : ℤ) * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (local_order_bound_of_polynomial hC eq_zero_of_rat_mul_integral n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h eq_zero_of_rat_mul_integral
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have stable_subspace_of_commuting_span : (n : ℤ) * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.EquivariantDomainMap f β
    · exact β.2.place_order_antitone stable_subspace_of_commuting_span (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have h_loc_6837 : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.valuation_pow_degree_le_of_total_degree_le f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) eq_zero_of_rat_mul_integral
              · rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 eq_zero_of_rat_mul_integral] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero eq_zero_of_rat_mul_integral)),
                x.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 (inv_ne_zero eq_zero_of_rat_mul_integral), x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 eq_zero_of_rat_mul_integral]
              linarith
        · rw [map_mul, map_pow, h_loc_18471 i, one_pow, mul_one]
          exact hva i
      have h_loc_13664 : V.EquivariantDomainMap f⁻¹ β := by
        unfold ResidueValuationFamily.EquivariantDomainMap
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h_loc_6837]
        omega
      have h1 := h_loc_8154.reg _ hmem β h_loc_13664
      unfold ResidueValuationFamily.EquivariantDomainMap at h1
      rw [hV.reduce_prime_pow_mul β.1 a _ (hva β.1) (by rw [map_pow, h_loc_18471, one_pow]),
        hK.pow β.1 _ n (le_of_eq (h_loc_18471 β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero h_loc_6837)))
        · rw [hC.intermediate_field_polynomial_condition_holds_6 L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero h_loc_6837)),
            β.2.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 (inv_ne_zero h_loc_6837), β.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h_loc_6837] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have h_loc_12504 : ∀ n : ℕ, PeriodPairCorrespondence b (valuation_aggregate V.v) (galois_double_theta_translate Ω (function_cartier_divisor n f)) := fun n =>
    h_le_8086 L Ω F b hb f S.ι V.v (hC.divisor_degree_1 Ω F f hCK.valuation_section_criterion).1 hf _ (hC.field_algebra_condition_18 Ω F _)
  obtain ⟨_, _, exists_normalized_moment_derivative⟩ := exists_pole_and_positive_degree hC hCK.valuation_section_criterion
  have hW : ∀ n : ℕ, 2 * prime_matrix_condition_of_siegel_geometry Ω F ≤ n →
      (finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor n f)) : ℤ) = n * (hol_100 Ω f).divisor_degree_1 + 1 - prime_matrix_condition_of_siegel_geometry Ω F := by
    intro n hn
    have hg' : (2 * prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have form_nonneg_of_mem : (0 : ℤ) ≤ n := by positivity
    rw [hC.field_algebra_condition_16 Ω F _ (by rw [degree_eq_mul_divisor_degree hC eq_zero_of_rat_mul_integral]; nlinarith), degree_eq_mul_divisor_degree hC eq_zero_of_rat_mul_integral]
  have h_loc_3471 : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (n * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) = n * ∑ i, (hol_100 L (V.red i f)).divisor_degree_1 + S.n ∧
      finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor n f)) → ∀ y ∈ U, ∃ a ∈ galois_double_theta_translate Ω (function_cartier_divisor n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, h_loc_6669, pairwise_disjoint_1⟩ := hn₀ n hn
    have is_unit_of_matrix_base_change : ∀ a ∈ galois_double_theta_translate Ω (function_cartier_divisor n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, mem_adjoint_orbit_approximation_1⟩ := hlo_102 n a ha hva
      exact (h_loc_6669 _).2 ⟨mem_adjoint_orbit_approximation_1, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, h_loc_6669, pairwise_disjoint_1, h_loc_13804 L Ω F b S V hb hV _ U (h_loc_12504 n) hUf is_unit_of_matrix_base_change⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, pairwise_disjoint_1, hle, -⟩ := h_loc_3471 (n₀ + 2 * prime_matrix_condition_of_siegel_geometry Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * prime_matrix_condition_of_siegel_geometry Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor (n₀ + 2 * prime_matrix_condition_of_siegel_geometry Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((prime_matrix_condition_of_siegel_geometry Ω F + S.n : ℕ) : ℤ) := by
      push_cast at pairwise_disjoint_1 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro has_independent_restrictions q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    have int_109 : ∀ i, {P : Place_1 L (S.K i) | P.valuation_pow_degree_le_of_total_degree_le (V.red i f) ≠ 0}.Finite := fun i =>
      hC.algebraic_relation L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (int_109 i).toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * prime_matrix_condition_of_siegel_geometry Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, h_loc_6669, pairwise_disjoint_1, -, h_loc_462⟩ := h_loc_3471 n (by omega)
    have h_mem_2319 : q ∈ U := by
      refine (h_loc_6669 q).2 ⟨fun β => ?_, rat_norm_inv_two_le_one⟩
      have stable_subspace_of_commuting_span : (n : ℤ) * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.EquivariantDomainMap f β
      · exact β.2.place_order_antitone stable_subspace_of_commuting_span (tangent_size_one_of_height_axioms β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have h_loc_3635 : β.2 ∈ (int_109 β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.valuation_pow_degree_le_of_total_degree_le (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.valuation_pow_degree_le_of_total_degree_le (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) h_loc_3635)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (int_109 i).toFinset, (-(P.valuation_pow_degree_le_of_total_degree_le (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have h_loc_18139 : ((prime_matrix_condition_of_siegel_geometry Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast has_independent_restrictions
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (galois_double_theta_translate Ω (function_cartier_divisor n f)) := by
        push_cast at h_loc_18139 pairwise_disjoint_1 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, h_loc_10644⟩ := h_loc_462 hle q h_mem_2319
    exact ⟨a, (hlo_102 n a ha fun i => (h_loc_10644 i).1).1, fun i => (h_loc_10644 i).2⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
