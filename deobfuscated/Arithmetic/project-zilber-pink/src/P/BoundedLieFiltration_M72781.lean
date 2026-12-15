module
public import P.FilteredNilpotentGenerators_M85748
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev BoundedLieFiltration := Fin 3 ⊕ Bool
abbrev fail {NormalizedWeightCoordinates : Type} : BoundedLieFiltration ⊕ NormalizedWeightCoordinates := .inl (.inr true)

variable {J z κ : ℕ} {polar_bilinear_form NormalizedWeightCoordinates : Type} [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates]

def exists_unimodular_of_eval_independent (st : AnalyticParametrization J z) (f : BoundedLieFiltration) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encard_le_of_finset_card_le (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (st : AnalyticParametrization J z) : BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F := Sum.elim (fun f => algebraic_independent_of_adjoin_eq_top (exists_unimodular_of_eval_independent st f)) (nm st)

lemma encard_le_of_unique_relation (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) : (encard_le_of_finset_card_le nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma left_weight_one_iff_unimodular (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (st : AnalyticParametrization J z) (f : BoundedLieFiltration) : encard_le_of_finset_card_le nm st (.inl f) = 1 ↔ exists_unimodular_of_eval_independent st f := @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _

def common_zero_iff_of_span_eq (c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (f : BoundedLieFiltration) : ℕ := #{b | c b (.inl f) = 1}
def filtration_support_bound (κ m : ℕ) (s : finite_support_data) (f : BoundedLieFiltration) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def lie_filtration_index (κ m : ℕ) (s : finite_support_data) (f : BoundedLieFiltration) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def bounded_coefficient_condition (κ : ℕ) (s : finite_support_data) (c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) : Prop :=
  ∀ f, filtration_support_bound κ (card polar_bilinear_form) s f ≤ common_zero_iff_of_span_eq c f ∧ common_zero_iff_of_span_eq c f ≤ lie_filtration_index κ (card polar_bilinear_form) s f

lemma bounded_coefficient_condition.card_failure_support_le {c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (h : bounded_coefficient_condition κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma period_growth_of_dvd (c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (f : BoundedLieFiltration) : common_zero_iff_of_span_eq c f ≤ card polar_bilinear_form := card_le_univ _

lemma support_condition_iff (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (s : finite_support_data) (st : polar_bilinear_form → AnalyticParametrization J z) :
    bounded_coefficient_condition κ s (fun b => encard_le_of_finset_card_le nm (st b)) ↔ parametrization_support_condition κ s st := by
  have hc (f : BoundedLieFiltration) : common_zero_iff_of_span_eq (fun b => encard_le_of_finset_card_le nm (st b)) f = #{b | exists_unimodular_of_eval_independent (st b) f} := by simp only [common_zero_iff_of_span_eq, left_weight_one_iff_unimodular]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card polar_bilinear_form ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card polar_bilinear_form := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card polar_bilinear_form := card_le_univ _
  have hd (c : Fin 3) : faithful_killing_representation st c ≤ card polar_bilinear_form := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → faithful_killing_representation st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ faithful_killing_representation st 0 + faithful_killing_representation st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [faithful_killing_representation, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | exists_unimodular_of_eval_independent (st b) (.inl c)} = faithful_killing_representation st c := by
    unfold faithful_killing_representation; congr 1; ext; simp [exists_unimodular_of_eval_independent]
  have e1 : #{b | exists_unimodular_of_eval_independent (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [exists_unimodular_of_eval_independent]
  have e2 : #{b | exists_unimodular_of_eval_independent (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [exists_unimodular_of_eval_independent]
  rcases s with _ | _ | _ <;>
    simp only [bounded_coefficient_condition, parametrization_support_condition, filtration_support_bound, lie_filtration_index, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma weighted_coefficient_independence (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (s : finite_support_data) (T : polar_bilinear_form → (BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) → DifferentialHeightData)
    (hT : ∀ b c, (¬ ∃ st, encard_le_of_finset_card_le nm st = c) → T b c = 0) :
    ∑ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s c) * ∏ b, T b (c b) =
      ∑ st : polar_bilinear_form → AnalyticParametrization J z, algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ s st) * ∏ b, T b (encard_le_of_finset_card_le nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => encard_le_of_finset_card_le nm (st b))
    (fun _ _ h => funext fun b => encard_le_of_unique_relation nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [support_condition_iff]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, encard_le_of_finset_card_le nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma active_count_indicator_bound {w : ℕ} {act : (ι → F) → polar_bilinear_form → F} (ha : ∀ j, depends_on_one_coordinate (act · j)) (hw : card polar_bilinear_form < 2 ^ (w + 1))
    (lo hi : ℕ) : joint_weight_filtration (40 * (card polar_bilinear_form + 1) * (w + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card polar_bilinear_form
  · have hn (j : polar_bilinear_form) : depends_on_one_coordinate fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := matrix_reduction_degree_bound hn hw (n := card polar_bilinear_form - lo) (by omega)
    have h2 := matrix_reduction_degree_bound ha hw (n := min hi (card polar_bilinear_form)) (by omega)
    refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_and h1 h2) (le_of_eq (by ring))) fun x => indicator_congr ?_
    have shifted_commutator_sandwich_eq_zero : matrix_reduction_of_auxiliary_bounds (fun b => act x b = 1) (card polar_bilinear_form) = #{b | act x b = 1} := by
      rw [reduction_eq_filter_card]; congr
    have mul_106 : matrix_reduction_of_auxiliary_bounds (fun b => act x b + 1 = 1) (card polar_bilinear_form) = #{b | ¬ act x b = 1} := by
      rw [reduction_eq_filter_card]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases eq_zero_or_one_2 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : depends_on_one_coordinate fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_ternary hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => indicator_congr ?_
    have : #{b | act x b = 1} ≤ card polar_bilinear_form := card_le_univ _
    simp only [iff_false]
    omega

lemma residual_independence_degree_bound {w : ℕ} {c : (ι → F) → polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (hc : ∀ j k, depends_on_one_coordinate (c · j k)) (hw : card polar_bilinear_form < 2 ^ (w + 1))
    (s : finite_support_data) : joint_weight_filtration (200 * (card polar_bilinear_form + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s (c x)) :=
  growth_le_of_power_bound (joint_weight_filtration_forall fun f => active_count_indicator_bound (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (filtration_support_bound κ (card polar_bilinear_form) s f) (lie_filtration_index κ (card polar_bilinear_form) s f))
    (le_of_eq (by simp only [BoundedLieFiltration, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma exists_finite_sign_parametrization {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.BaseChangeCompatibility j φ → ∀ t, joint_weight_filtration 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let complexity_select_option : T → T → F := fun t t' => algebraic_independent_of_adjoin_eq_top (t' = t)
  have hs : complexity_select_option.Injective := fun t t' h => by
    have := congrFun h t
    simp only [complexity_select_option, indicator_eq_one_of_true rfl] at this
    exact (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun complexity_select_option (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, antilinear_part_eq, wed_100, hφ⟩ t => ?_⟩
  have hh : V.BaseChangeCompatibility j ψ' := ⟨tb, e.trans antilinear_part_eq, wed_100, hφ⟩
  have hg (k : T ⊕ A) : depends_on_one_coordinate fun u : A → F => Sum.elim (complexity_select_option t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => complexity_select_option t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine joint_weight_filtration_congr (joint_weight_filtration.exists_integral_matrix_of_real_roots hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
