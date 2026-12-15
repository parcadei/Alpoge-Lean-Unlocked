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

def height_family_compatibility {l} (𝓜 : FiniteEvaluationScheme l) (P : IndexedFrame) (k σ₁ a I n : ℕ) {RationalMatrixFamilyBounds : Type} [Fintype RationalMatrixFamilyBounds] (f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  ∃ (R X Λ C FiniteComparisonData : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype FiniteComparisonData)
    (st : X → Λ → (R → F) → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))) (op : X → C → (R → F) → (Λ → BoundedLatticePairs l) → DifferentialHeightData)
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
    ∀ κ x, V κ x = ∑ y : FiniteComparisonData → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (integral_family_condition_2 V : Val) (D i₀ l s I : ℕ) (p : MonomialParameters), 0 < D → integral_family_condition_2.Le V → integral_family_condition_2.AffineRelationSystem D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → integral_family_condition_2.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @valuation_support_condition V D j p l s ∧ @permutation_bound_condition V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : FiniteEvaluationScheme l, card 𝓜.PrimitiveIdempotentData ≤ card (@padic_presentation_condition integral_family_condition_2) + a * I ∧ (∀ k, card (𝓜.ConjugateIntegralOrder k) ≤ integral_family_condition_2.a + a) ∧
      (∀ k, @auxiliary_coefficient_polynomial V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Pl : Type) [Fintype Pl] (P : IndexedFrame), 1 ≤ y →
        card Pl ≤ y → n = (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T' → (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.DifferentialGeneratingSystem.D → P.i₀ = i₀ → P.DifferentialGeneratingSystem.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.DifferentialGeneratingSystem.s ≤ P.h →
        p.AuxiliarySizeBounds P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (modular_matrix_space T → Pl → F) → DifferentialHeightData, @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y f → height_family_compatibility 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma finite_matrix_family_of_support {p : IndexedFrame} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → DifferentialHeightData}
    {scaled_pair_sum : R → Option (ℕ × Bool)} {V : (R → F) → X → DifferentialHeightData} (H : finite_matrix_family_condition p k f scaled_pair_sum V) (he : ∀ κ x, LieSupportProjector 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.DifferentialGeneratingSystem.Flat p.i₀ (p.i₀ + (k + k')) p.h) : finite_matrix_family_condition p (k + k') f scaled_pair_sum V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).prime_measure_scale_estimate hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma block_evaluation_bound {l D₀ local_congruence_of_intertwining z k k' km σ₁ h_arg_12568 nR N K log_growth_bound_1 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : FiniteEvaluationScheme l} {integral_family_condition_2 : Val}
    {h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2} {RationalMatrixFamilyBounds D : Type} [Fintype RationalMatrixFamilyBounds] [Fintype D] {Γ : BlockMatrixModel (Fin z) z} {P : IndexedFrame} {p : MonomialParameters}
    {f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData}
    (H : ClosedProjectiveEmbedding ⟨finite_evaluation_model h D₀ local_congruence_of_intertwining, RationalMatrixFamilyBounds, z, Γ, P, p, k, km, σ₁, h_arg_12568, f⟩ 0 D nR N K log_growth_bound_1 s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.DifferentialGeneratingSystem.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (abv_100 : 2 * B' ≤ a * n) : height_family_compatibility 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, scaled_pair_sum, V, a2, hR, ⟨C, _, st, op, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149⟩,
    a3, -, le_one_sub_inv_mul⟩, iterate_two_pow_le_ack⟩ := H
  dsimp only at *
  have c0 : Γ.hom_100 0 = Γ.S + 1 := by simp [BlockMatrixModel.hom_100]
  have curve_point_vanishing_of_fiber_hypotheses : Γ.hom_100 0 ≤ 2 ^ (a * I) := by omega
  have integer_ring_criterion_of_saturation : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, Num_100 σ₁ scaled_pair_sum κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    scaled_multiplicity_sum_le (le_one_sub_inv_mul κ hκ) (by exact_mod_cast iterate_two_pow_le_ack)
  have he : ∀ κ x, LieSupportProjector 0 (P.i₀ + k) (V κ x) := fun κ x => hlo_149 κ x ▸ LieSupportProjector.pol_100 fun a _ =>
    (LieSupportProjector.witt_filtration_finset_prod fun v _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun j _ => (auxiliary_height_bound v j κ).2.1 _)).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => ArithmeticLevelConditions.encode_label π (m · · κ) (st · · κ) v i,
    fun v j κ => ArithmeticLevelConditions.directional_height_data π cl (m · · κ) (op · · κ) v j, scaled_pair_sum, V, finite_matrix_family_of_support hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => ArithmeticLevelConditions.exists_encode_left _ _ _ (ideal_polynomial_data κ o), fun κ t => ArithmeticLevelConditions.encode_label_dichotomy .., fun κ x => (hlo_149 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(Pol_101.map (def_100 v i) (Option.map (·.map Sum.inl))).bounded_labels_of_atlas curve_point_vanishing_of_fiber_hypotheses curve_point_vanishing_of_fiber_hypotheses,
      (Pol_101.map (a3 ..) (ArithmeticLevelConditions.matrix_branch_choice π RationalMatrixFamilyBounds v i)).bounded_labels_of_atlas integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses]
  · rintro v (i | i)
    exacts [(Pol_101.map (par_102 v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).bounded_labels_of_atlas curve_point_vanishing_of_fiber_hypotheses curve_point_vanishing_of_fiber_hypotheses,
      (Pol_101.map (a3 ..) (ArithmeticLevelConditions.indexed_height_function cl (BoundedLatticePairs l) i)).bounded_labels_of_atlas integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses]
  · rintro v (i | i) κ
    · exact ((auxiliary_height_bound v i κ).exists_polynomial_lift_with_support fun j => some (Sum.inl j)).1
    · simp only [ArithmeticLevelConditions.directional_height_data, ArithmeticLevelConditions.indexed_height_function, Sum.elim_inr]
      split_ifs
      exacts [(evaluation_height_condition_2.eq (D := D₀) (local_congruence_of_intertwining := local_congruence_of_intertwining) (i := 0) h ..).1, .inl rfl]
  · have shifted_commutator_sandwich_eq_zero := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have mul_106 := ArithmeticLevelConditions.period_series_relation π cl (m · · κ) (st · · κ) (op · · κ)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := polynomial_matrix_data_1 κ hκ
    rw [← prime_index_count_eq_card, ← prime_index_count_eq_card]
    exact mul_106.trans (by omega)
  · rw [← prime_index_count_eq_card]
    refine (Nat.mul_le_mul_left _ (ArithmeticLevelConditions.encoded_pair_count π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans abv_100
  · exact ArithmeticLevelConditions.value_1 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma compact_product_measure_estimate {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : WeightFiltrationSplitting hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : FiniteEvaluationScheme l} {integral_family_condition_2 : Val} (hM : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) {p : MonomialParameters} {P : IndexedFrame}
    (hV : integral_family_condition_2.AffineRelationSystem P.DifferentialGeneratingSystem.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : integral_family_condition_2.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (finite_evaluation_model hM P.DifferentialGeneratingSystem.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T') (hT : (integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.DifferentialGeneratingSystem.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.DifferentialGeneratingSystem.s ≤ P.h)
    (hp : p.AuxiliarySizeBounds P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (modular_matrix_space T → Pl → F) → DifferentialHeightData} (hφ : @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y φ) :
    height_family_compatibility 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, CommonModulusApproximation_1 c (card D) a I z := ⟨_, large_degree_power_bounds hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := log_terms_le_fractional_powers a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have exi_122 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have evr_100 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have blm_100 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.lattice_height_data_1).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have def_100 : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have prime_bound_of_valuation_reduction : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (siegel_representation_condition hM P.DifferentialGeneratingSystem.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (prime_bound_of_valuation_reduction.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' exi_122 evr_100 blm_100
    (affine_relation_of_decomposition hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have par_102 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [prime_bound_of_valuation_reduction] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine block_evaluation_bound (h := hM) H hF exi_122 def_100 ?_ par_102 ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem exists_quartic_duplication_matrix (hR : valuation_growth_principle) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (modular_matrix_space k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (modular_matrix_space k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (modular_matrix_space k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun integral_family_condition_2 V D₀ i₀ l s I p h_loc_8654 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_bounded_sign_labeling fl β ld h_loc_8654 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (dot_product_singleton_words k).trans (Nat.add_le_add_left iterate_two_pow_le_ack _), ad_cube_apply_eq_ad_apply, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ le_one_sub_inv_mul
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_loc_19178 rfl hF hc hp φ hφ
  exact compact_product_measure_estimate hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 h_loc_19178)⟩) hs hI hα (number_field_polynomial_data_2 _ h_loc_19178) ε hy hP
    hn hT hσ hF hc hp hφ

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
