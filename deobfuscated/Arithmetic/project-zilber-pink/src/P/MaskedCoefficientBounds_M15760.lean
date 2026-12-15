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
  rcases eq_zero_or_one_2 (a (.inl true)) with h1 | h1 <;> rcases eq_zero_or_one_2 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [assignment_compatible, Bool.forall_bool, h0, h1, algebraic_independent_of_adjoin_eq_top]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [assignment_compatible, Bool.forall_bool, h0, h1, algebraic_independent_of_adjoin_eq_top]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [assignment_compatible, Bool.forall_bool, h0, h1, algebraic_independent_of_adjoin_eq_top]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [wed_100, wt, e] at h

lemma MaskedCoefficientBounds.exp (h : MaskedCoefficientBounds D i p γ A) : finite_family_count_condition D i p 1 0
    (fun y : Bool × Bool × L → F => algebraic_independent_of_adjoin_eq_top (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : weighted_index_family (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (finite_family_count_condition.tendsto_of_flat_valuation_transfer h.exi_200).congr (fun _ => rfl) fun y k => ?_
  rw [sum_pi_sum_type_mul]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : wed_100 a ≤ 1
  · obtain ⟨t0, exc_101⟩ := exists_unique_compatible_assignment hl
    have e1 : ∀ t, (algebraic_independent_of_adjoin_eq_top (assignment_compatible a t) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top (t = t0) := fun t => indicator_congr (exc_101 t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (exc_101 t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [algebraic_independent_of_adjoin_eq_top, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, indicator_eq_zero_of_not ht]) (by simp)]
    rw [e1, indicator_eq_one_of_true rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (algebraic_independent_of_adjoin_eq_top (f = k) : DifferentialHeightData) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra eva_108
        exact hl (h.lattice_height_data_2 true a θ _ eva_108))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma finite_family_count_comp {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → DifferentialHeightData} {f' : X → B → DifferentialHeightData} {n : X → B → Bool → ℕ}
    (h : finite_family_count_condition D i p u m f f' n) (r : X' → X) :
    finite_family_count_condition D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma masked_coefficient_pair_identity (h : MaskedCoefficientBounds D i p γ A) (C : PermutationTripleEncoding π) (r : J × Bool) : finite_family_count_condition D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      algebraic_independent_of_adjoin_eq_top (∀ b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)))
    (fun X μ => C.field_range_le_of_ratios_generate A X r μ) fun _ μ b => if C.bool_pair_map r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.bool_pair_map r = r
  · have hc : finite_family_count_condition D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        algebraic_independent_of_adjoin_eq_top (∀ b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)))
        (fun X (_ : Unit) => algebraic_independent_of_adjoin_eq_top (∀ b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)))
        fun _ _ _ => 0 :=
      finite_family_count_condition.const (fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ => by simpa using integral_bound_le_one (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : weighted_index_family (Bool ⊕ R) w → F,
        C.field_range_le_of_ratios_generate A X r μ = algebraic_independent_of_adjoin_eq_top (μ = 0) * algebraic_independent_of_adjoin_eq_top (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [PermutationTripleEncoding.field_range_le_of_ratios_generate, hr, ↓reduceIte, indicator_mul_indicator]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [indicator_eq_zero_of_not hμ]; ring) (by simp)]
    simp
  · refine (finite_family_count_comp h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.bool_pair_map r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [PermutationTripleEncoding.field_range_le_of_ratios_generate, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma bool_pair_compatibility_iff (C : PermutationTripleEncoding π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.SubmoduleLimitModel) b k, X (cond b (C.bool_pair_map r) r) (false, k) = X (cond (!b) (C.bool_pair_map r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.bool_pair_map p) (true, k) := by
  constructor
  · intro H p k
    rcases C.rep_eq_or_bool_pair_map p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.bool_pair_map_involutive] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.bool_pair_map_involutive] using H (C.bool_pair_map r) k

lemma weight_eq_card_filter (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J × Bool → weighted_index_family (Bool ⊕ R) w → F) (b) :
    lie_102 (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m) b = #{p : J × Bool | C.transformed_chart_value p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold lie_102
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [PermutationTripleEncoding.height_estimate_of_quartic_duplication, residual_weight_eq e₁ e₂ e₃ hk, chart_false_coordinate_eval e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.transformed_chart_value q.2 q.1 := by
      by_contra hq
      simp [indicator_eq_zero_of_not hq] at h2
    refine ⟨hq, ?_⟩
    simpa [indicator_eq_one_of_true (C.action_ne_self hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [indicator_eq_one_of_true hq, indicator_eq_one_of_true (C.action_ne_self hq), h1]

lemma sum_indicator_nonfixed_pairs (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (μ : C.SubmoduleLimitModel → weighted_index_family (Bool ⊕ R) w → F) (b) :
    lie_102 (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.SubmoduleLimitModel, if C.bool_pair_map r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.transformed_chart_value q.2 q.1 → (C.rep q).1 = C.bool_pair_map q := fun q hq => by
    simp [PermutationTripleEncoding.rep, hq]
  have eva_108 : ∀ q : J × Bool, C.transformed_chart_value q.2 q.1 → C.bool_pair_map q ≠ q := fun q hq e =>
    C.action_ne_self hq ((C.bool_pair_fixed_iff q).1 e)
  rw [weight_eq_card_filter e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.bool_pair_map r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.bool_pair_map_involutive]
    exact ⟨fun e => eva_108 q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.bool_pair_fixed_iff r.1).2 e)
    refine ⟨(C.transformed_chart_involution_iff_not hs).2 r.2, ?_⟩
    rw [C.rep_bool_pair_map, C.rep_val]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.bool_pair_map (C.rep q).1 = q
    rw [hrep q hq.1, C.bool_pair_map_involutive]
  · intro r _
    rw [C.rep_bool_pair_map, C.rep_val]

theorem lipschitz_on_paired_subspace (hk : card J ≤ 2 ^ k) (h : MaskedCoefficientBounds D i p γ A) (hc : IndexedClassPresentation c π) :
    finite_family_count_condition D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => algebraic_independent_of_adjoin_eq_top (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) fun _ y => lie_102 y := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  have H := (finite_family_count_condition.witt_filtration_finset_prod fun r : C.SubmoduleLimitModel => masked_coefficient_pair_identity h C r.1).combine_projector_height_bounds (fun _ (_ : J × L → F) => (1 : DifferentialHeightData))
    (fun x v => mul_vec_mem_ideal x v) (fun _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.SubmoduleLimitModel => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [mul_vec_bool_pair_compatibility C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, prod_indicator_eq_indicator_forall, indicator_congr (bool_pair_compatibility_iff C (mul_vec_mem_ideal x v))]
  · rw [sum_field_realizations e₁ e₂ e₃ hk h.mask hc C x (fun y => algebraic_independent_of_adjoin_eq_top (lie_102 y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (lie_102 (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (sum_indicator_nonfixed_pairs e₁ e₂ e₃ hk C μ)]

theorem paired_sum_le_twice_embedding_bound (hk : card J ≤ 2 ^ k) (h : finite_family_condition_6 A) (hc : IndexedClassPresentation c π) {x y}
    (n : operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * lie_102 y b := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  obtain ⟨m, hm, rfl⟩ := exists_invariant_height_representation e₁ e₂ e₃ hk h hc C n
  rw [weight_eq_card_filter e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.transformed_chart_value q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.bool_pair_map) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.bool_pair_map) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PermutationTripleEncoding.height_estimate_of_quartic_duplication, residual_weight_eq e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [indicator_eq_one_of_true hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.transformed_chart_value r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.bool_pair_map r, ?_, C.bool_pair_map_involutive r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.transformed_chart_involution_iff_not hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem coordinates_of_nonzero_realization (hk : card J ≤ 2 ^ k) (h : finite_family_condition_6 A) (hc : IndexedClassPresentation c π) : ∃ ρ : J → Bool → F, ∀ x y,
    operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := nonempty_permutation_triple_encoding π
  refine ⟨fun j s => algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := exists_invariant_height_representation e₁ e₂ e₃ hk h hc C n
  exact chart_false_coordinate_eval e₁ e₂ e₃ hk C _ j s o

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
