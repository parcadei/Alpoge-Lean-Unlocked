module

public import P.ExistsRootReflectionMatrix_M57481
public import P.ValuationSupportOfAdmissibleIndex_M21004
public import P.DistLeOfApproximatesLinear_M16380
import P.FrobeniusDescentOfStable_M82024
import P.Value_M71802
import P.LogTermsLeFractionalPowers_M74376

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def height_family_compatibility {l} (𝓜 : FiniteEvaluationScheme l) (P : IndexedFrame) (k σ₁ a I n : ℕ) {RationalMatrixFamilyBounds : Type} [Fintype RationalMatrixFamilyBounds]
    (f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  ∃ (R X Λ C FiniteComparisonData : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype FiniteComparisonData)
    (st : X → Λ → (R → F) → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)))
    (op : X → C → (R → F) → (Λ → BoundedLatticePairs l) → DifferentialHeightData)
    (scaled_pair_sum : R → Option (ℕ × Bool)) (V : (R → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData), finite_matrix_family_condition P k f scaled_pair_sum V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card FiniteComparisonData ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, bou_103 (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, bou_103 (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.EtaleSolution Λ (op v c κ)) ∧
    (∀ κ, Num_100 σ₁ scaled_pair_sum κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : FiniteComparisonData → BoundedLatticePairs l,
      algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (integral_family_condition_2 V : Val) (D i₀ l s I : ℕ) (p : MonomialParameters), 0 < D → integral_family_condition_2.Le V → integral_family_condition_2.AffineRelationSystem D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      integral_family_condition_2.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @valuation_support_condition V D j p l s ∧ @permutation_bound_condition V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : FiniteEvaluationScheme l, card 𝓜.PrimitiveIdempotentData ≤ card (@padic_presentation_condition integral_family_condition_2) + a * I ∧ (∀ k, card (𝓜.ConjugateIntegralOrder k) ≤ integral_family_condition_2.a + a) ∧
      (∀ k, @auxiliary_coefficient_polynomial V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Pl : Type) [Fintype Pl] (P : IndexedFrame),
        1 ≤ y →
        card Pl ≤ y → n = (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T' → (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.DifferentialGeneratingSystem.D → P.i₀ = i₀ → P.DifferentialGeneratingSystem.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.DifferentialGeneratingSystem.s ≤ P.h →
        p.AuxiliarySizeBounds P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (modular_matrix_space T → Pl → F) → DifferentialHeightData, @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y f → height_family_compatibility 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma finite_matrix_family_of_support {p : IndexedFrame} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → DifferentialHeightData}
    {scaled_pair_sum : R → Option (ℕ × Bool)} {V : (R → F) → X → DifferentialHeightData} (H : finite_matrix_family_condition p k f scaled_pair_sum V)
    (he : ∀ κ x, LieSupportProjector 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.DifferentialGeneratingSystem.Flat p.i₀ (p.i₀ + (k + k')) p.h) : finite_matrix_family_condition p (k + k') f scaled_pair_sum V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega))).prime_measure_scale_estimate (hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma block_evaluation_bound {l D₀ local_congruence_of_intertwining z k k' km σ₁ h_arg_12568 nR N K log_growth_bound_1 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : FiniteEvaluationScheme l}
    {integral_family_condition_2 : Val}
    {h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2} {RationalMatrixFamilyBounds D : Type} [Fintype RationalMatrixFamilyBounds] [Fintype D] {Γ : BlockMatrixModel (Fin z) z} {P : IndexedFrame}
    {p : MonomialParameters}
    {f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData}
    (H : ClosedProjectiveEmbedding ⟨finite_evaluation_model h D₀ local_congruence_of_intertwining, RationalMatrixFamilyBounds, z, Γ, P, p, k, km, σ₁, h_arg_12568, f⟩ 0 D nR N K log_growth_bound_1 s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.DifferentialGeneratingSystem.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (abv_100 : 2 * B' ≤ a * n) : height_family_compatibility 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, scaled_pair_sum, V, hR, h_loc_15886,
    ⟨C, _, st, op, hΛ, hC, hst, pri_108, h_loc_14065, hN, h_mem_1813, hV⟩, hm, -, hΨ⟩, h_arg_2729⟩ := H
  have log_height_le_of_size_bound : Γ.hom_100 0 = Γ.S + 1 := by simp [BlockMatrixModel.hom_100]
  rw [log_height_le_of_size_bound] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.hom_100 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, LieSupportProjector 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact LieSupportProjector.pol_100 fun a _ => (LieSupportProjector.witt_filtration_finset_prod fun v _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul
      (LieSupportProjector.witt_filtration_finset_prod fun j _ => (show evaluation_height_condition_2 𝓜 D₀ local_congruence_of_intertwining _ _ _ from h_loc_14065 v j κ).2.1 _)).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => ArithmeticLevelConditions.encode_label π (m · · κ) (st · · κ) v i,
    fun v c κ => ArithmeticLevelConditions.directional_height_data π cl (m · · κ) (op · · κ) v c, scaled_pair_sum, V, finite_matrix_family_of_support h_loc_15886 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => ArithmeticLevelConditions.exists_encode_left _ _ _ (h_mem_1813 κ o),
    fun κ t => ArithmeticLevelConditions.encode_label_dichotomy _ _ _ t, fun κ x => (hV κ x).trans (ArithmeticLevelConditions.value_1 ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).bounded_labels_of_atlas hs0 hs0,
      ((hm i.1 _).map (ArithmeticLevelConditions.matrix_branch_choice π RationalMatrixFamilyBounds v i)).bounded_labels_of_atlas hz2 hs0]
  · rintro v (j | i)
    exacts [((pri_108 v j).map fun g (w : Λ ⊕ D × Bool × Fin z → BoundedLatticePairs l) => g (w ∘ Sum.inl)).bounded_labels_of_atlas hs0 hs0,
        ((hm i.1 _).map (ArithmeticLevelConditions.indexed_height_function cl (BoundedLatticePairs l) i)).bounded_labels_of_atlas hz2 hs0]
  · rintro v (j | i) κ
    exacts [(evaluation_height_condition_2.exists_polynomial_lift_with_support (show evaluation_height_condition_2 𝓜 D₀ local_congruence_of_intertwining _ _ _ from h_loc_14065 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show ArithmeticLevelConditions.indexed_height_function cl (BoundedLatticePairs l) i _ = 1 ∨ 𝓜.EtaleSolution _ (ArithmeticLevelConditions.indexed_height_function cl (BoundedLatticePairs l) i _)
      unfold ArithmeticLevelConditions.indexed_height_function; split_ifs
      exacts [(evaluation_height_condition_2.eq (D := 0) (local_congruence_of_intertwining := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := scaled_multiplicity_sum_le (hΨ κ hκ) h_arg_2729
    have c1 := ArithmeticLevelConditions.period_series_relation (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := ArithmeticLevelConditions.encoded_pair_count (z := z) π (m · · κ) (st · · κ)
    rw [prime_index_count_eq_card, prime_index_count_eq_card] at c1
    rw [prime_index_count_eq_card] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma compact_product_measure_estimate {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : WeightFiltrationSplitting hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : FiniteEvaluationScheme l} {integral_family_condition_2 : Val} (hM : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) {p : MonomialParameters} {P : IndexedFrame}
    (hV : integral_family_condition_2.AffineRelationSystem P.DifferentialGeneratingSystem.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : integral_family_condition_2.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (finite_evaluation_model hM P.DifferentialGeneratingSystem.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T') (hT : (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.DifferentialGeneratingSystem.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.DifferentialGeneratingSystem.s ≤ P.h)
    (hp : p.AuxiliarySizeBounds P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (modular_matrix_space T → Pl → F) → DifferentialHeightData}
    (hφ : @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y φ) :
    height_family_compatibility 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := large_degree_power_bounds (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := log_terms_le_fractional_powers (α := integral_family_condition_2.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have map_ring_bifiltration_exp_mul_exp : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.lattice_height_data_1, Nat.mul_le_mul_right (2 * n) hD]
  have lie_bracket_matrix_intertwine : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have polynomial_differentiation : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (siegel_representation_condition hM P.DifferentialGeneratingSystem.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 map_ring_bifiltration_exp_mul_exp (affine_relation_of_decomposition hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact block_evaluation_bound (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) lie_bracket_matrix_intertwine
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I polynomial_differentiation])) (by linarith [Nat.zero_le (c * B)])

theorem exists_quartic_duplication_matrix (hR : valuation_growth_principle) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (modular_matrix_space k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG h_le_7775 hβ h_diff_61 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG h_le_7775 hβ h_diff_61
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (modular_matrix_space k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (modular_matrix_space k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro integral_family_condition_2 V D₀ i₀ l s I p h_loc_8654 hle h_ne_5 hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := exists_bounded_sign_labeling fl β ld h_loc_8654 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_loc_19178 hi hF hc hp φ hφ
  subst hi
  exact compact_product_measure_estimate hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(h_ne_5 t).1, (h_ne_5 t).2.1, fun v => ((h_ne_5 t).2.2 v).trans (by exact_mod_cast h_loc_19178)⟩)
    hs hI hα
    (h4 _ h_loc_19178) ε hy hP hn hT hσ hF hc hp hφ

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
