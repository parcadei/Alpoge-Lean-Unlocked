module

public import P.FieldRangeLeOfRatiosGenerate_M77604
public import P.SupportTransferOfAdmissible_M21893
public import P.TendstoOfFlatValuationTransfer_M55284

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : MonomialParameters}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData} {c : J → Option (Bool × Fin τ) → F}

structure MaskedCoefficientBounds (D i : ℕ) (p : MonomialParameters) (γ : ℝ) (A : Bool → (weighted_index_family (Bool ⊕ R) w ⊕ Bool × L → F) → DifferentialHeightData) : Prop where
  mask : finite_family_condition_6 A
  lattice_height_data_2 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → wed_100 a ≤ 1
  exi_200 : ∀ y : Bool × Bool × L → F, IndicatorDecomposition D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeight_1 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * wed_100 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def lie_102 {T : Type} (y : (J × EvenHeightInequalities (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma exists_unique_compatible_assignment {a : Bool ⊕ R → F} (h : wed_100 a ≤ 1) : ∃ t, ∀ t', assignment_compatible a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : wed_100 a = 2 := by simp [wed_100, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases eq_zero_or_one_2 (a (.inl false)) with h0 | h0 <;> rcases eq_zero_or_one_2 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [assignment_compatible, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [assignment_compatible, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [assignment_compatible, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma MaskedCoefficientBounds.exp (h : MaskedCoefficientBounds D i p γ A) : finite_family_count_condition D i p 1 0
    (fun y : Bool × Bool × L → F => algebraic_independent_of_adjoin_eq_top (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : weighted_index_family (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (finite_family_count_condition.tendsto_of_flat_valuation_transfer h.exi_200).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_pi_sum_type_mul (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → DifferentialHeightData) (I : finite_support_data → DifferentialHeightData),
      ∑ t, I t * ∑ a, algebraic_independent_of_adjoin_eq_top (assignment_compatible a t) * S a = ∑ a, (∑ t, I t * algebraic_independent_of_adjoin_eq_top (assignment_compatible a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (algebraic_independent_of_adjoin_eq_top ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := exists_unique_compatible_assignment (h.lattice_height_data_2 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (algebraic_independent_of_adjoin_eq_top (_ = t)), sum_indicator_eq_mul]
  simp only [(ht t).2 rfl _, indicator_eq_one_iff_2]

lemma finite_family_count_comp {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → DifferentialHeightData} {f' : X → B → DifferentialHeightData} {n : X → B → Bool → ℕ}
    (h : finite_family_count_condition D i p u m f f' n) (r : X' → X) :
    finite_family_count_condition D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma masked_coefficient_pair_identity (h : MaskedCoefficientBounds D i p γ A) (C : PermutationTripleEncoding π) (r : J × Bool) : finite_family_count_condition D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      algebraic_independent_of_adjoin_eq_top (∀ b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)))
    (fun X μ => C.field_range_le_of_ratios_generate A X r μ) fun _ μ b => if C.bool_pair_map r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.bool_pair_map r = r
  · refine ((finite_family_count_condition.const (m := 0) (f := fun X : J × Bool → Bool × L → F => algebraic_independent_of_adjoin_eq_top (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ => integral_bound_le_one _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [PermutationTripleEncoding.field_range_le_of_ratios_generate, n, ← mul_sum, indicator_and_1]
  · refine (finite_family_count_comp h.exp fun X q => X (cond q.1 (C.bool_pair_map r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [PermutationTripleEncoding.field_range_le_of_ratios_generate, n, ite_false, Ne, not_false_eq_true, true_and]

lemma bool_pair_compatibility_iff (C : PermutationTripleEncoding π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.SubmoduleLimitModel) b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.bool_pair_map p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_eq_or_bool_pair_map p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.bool_pair_map_involutive] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.bool_pair_map_involutive] using h (C.bool_pair_map r)]

lemma weight_eq_card_filter (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J × Bool → weighted_index_family (Bool ⊕ R) w → F) (b) :
    lie_102 (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m) b = #{p : J × Bool | C.transformed_chart_value p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [PermutationTripleEncoding.height_estimate_of_quartic_duplication, residual_weight_eq e₁ e₂ e₃ hk, chart_false_coordinate_eval e₁ e₂ e₃ hk, indicator_eq_one_iff_2, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.action_ne_self t])

lemma sum_indicator_nonfixed_pairs (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (μ : C.SubmoduleLimitModel → weighted_index_family (Bool ⊕ R) w → F) (b) :
    lie_102 (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.SubmoduleLimitModel, if C.bool_pair_map r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [weight_eq_card_filter e₁ e₂ e₃ hk, card_filter, sum_pair C.conjugate_dual_list_criterion]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_bool_pair_map, C.rep_val]
  by_cases n : C.bool_pair_map r = r
  · simp [n, r.2]
  · have := (C.transformed_chart_involution_iff_not (mt (C.bool_pair_fixed_iff _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [PermutationTripleEncoding.bool_pair_map, this]

theorem lipschitz_on_paired_subspace (hk : card J ≤ 2 ^ k) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π) :
    finite_family_count_condition D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => algebraic_independent_of_adjoin_eq_top (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) fun _ y => lie_102 y := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  refine (((finite_family_count_condition.witt_filtration_finset_prod fun r : C.SubmoduleLimitModel => masked_coefficient_pair_identity h C r).combine_projector_height_bounds (m' := card J * card L) (fun _ _ => 1) mul_vec_mem_ideal
    (fun _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_indicator_eq_indicator_forall, bool_pair_compatibility_iff, mul_vec_bool_pair_compatibility C]
  · simp only [sum_field_realizations e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (sum_indicator_nonfixed_pairs e₁ e₂ e₃ hk C _)]

theorem paired_sum_le_twice_embedding_bound (hk : card J ≤ 2 ^ k) (h : finite_family_condition_6 A) (hc : IndexedClassPresentation c π) {x y}
    (n : operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * lie_102 y b := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  obtain ⟨m, hm, rfl⟩ := exists_invariant_height_representation e₁ e₂ e₃ hk h hc C n
  rw [weight_eq_card_filter e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.bool_pair_map _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, PermutationTripleEncoding.height_estimate_of_quartic_duplication, residual_weight_eq e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := of_indicator_ne_zero (left_ne_zero_of_mul_eq_one hr)
  rw [indicator_eq_one_of_true ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.transformed_chart_value r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.bool_pair_map r, ⟨(C.transformed_chart_involution_iff_not ne).2 t, by rw [← hm]; exact hr⟩, C.bool_pair_map_involutive r⟩

theorem coordinates_of_nonzero_realization (hk : card J ≤ 2 ^ k) (h : finite_family_condition_6 A) (hc : IndexedClassPresentation c π) : ∃ ρ : J → Bool → F, ∀ x y,
    operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  refine ⟨fun j s => algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := exists_invariant_height_representation e₁ e₂ e₃ hk h hc C n
  exact chart_false_coordinate_eval e₁ e₂ e₃ hk C ..

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
