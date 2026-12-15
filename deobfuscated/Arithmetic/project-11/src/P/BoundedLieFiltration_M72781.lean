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

lemma encard_le_of_unique_relation (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) : (encard_le_of_finset_card_le nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma left_weight_one_iff_unimodular (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (st : AnalyticParametrization J z) (f : BoundedLieFiltration) : encard_le_of_finset_card_le nm st (.inl f) = 1 ↔ exists_unimodular_of_eval_independent st f :=
  @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _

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
  have e1 : ∀ c, common_zero_iff_of_span_eq (fun b => encard_le_of_finset_card_le nm (st b)) (.inl c) = faithful_killing_representation st c := fun c => by
    simp only [common_zero_iff_of_span_eq, faithful_killing_representation, left_weight_one_iff_unimodular]; convert rfl; rfl
  have e2 : common_zero_iff_of_span_eq (fun b => encard_le_of_finset_card_le nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [common_zero_iff_of_span_eq, left_weight_one_iff_unimodular, exists_unimodular_of_eval_independent]
  have spe_100 : card polar_bilinear_form ≤ common_zero_iff_of_span_eq (fun b => encard_le_of_finset_card_le nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(period_growth_of_dvd _ _).ge_iff_eq, common_zero_iff_of_span_eq, ← card_univ, card_filter_eq_iff]
    simp [left_weight_one_iff_unimodular, exists_unimodular_of_eval_independent]
  have finite_prime_condition_of_max_valuation_diff : (∀ b, st b ≠ .inr none) → faithful_killing_representation st 2 = 0 →
      common_zero_iff_of_span_eq (fun b => encard_le_of_finset_card_le nm (st b)) (.inr true) ≤ faithful_killing_representation st 0 + faithful_killing_representation st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [faithful_killing_representation, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [left_weight_one_iff_unimodular, mem_filter, mem_univ, true_and, exists_unimodular_of_eval_independent, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := period_growth_of_dvd fun b => encard_le_of_finset_card_le nm (st b)
  have analytic_at_of_local_condition := l (.inl 0); have l1 := l (.inl 1); have exists_square_decomposition_of_quartic := l (.inl 2)
  have exi_119 := l (.inr true); have exists_affine_fourth_power_repr := l (.inr false)
  rw [e1] at analytic_at_of_local_condition l1 exists_square_decomposition_of_quartic
  rcases s with _ | _ | _ <;>
    simp only [bounded_coefficient_condition, parametrization_support_condition, filtration_support_bound, lie_filtration_index, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, spe_100, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := finite_prime_condition_of_max_valuation_diff h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, exists_affine_fourth_power_repr, h.1, exi_119⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, exi_119⟩⟩

lemma weighted_coefficient_independence (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (s : finite_support_data) (T : polar_bilinear_form → (BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) → DifferentialHeightData)
    (hT : ∀ b c, (¬ ∃ st, encard_le_of_finset_card_le nm st = c) → T b c = 0) :
    ∑ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s c) * ∏ b, T b (c b) =
      ∑ st : polar_bilinear_form → AnalyticParametrization J z, algebraic_independent_of_adjoin_eq_top (parametrization_support_condition κ s st) * ∏ b, T b (encard_le_of_finset_card_le nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : polar_bilinear_form → AnalyticParametrization J z) b => encard_le_of_finset_card_le nm (st b))
    (fun a b h => funext fun i => encard_le_of_unique_relation nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra eva_108
    have : ∀ b, ∃ st, encard_le_of_finset_card_le nm st = c b := fun b => by
      by_contra h
      exact eva_108 (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [indicator_congr (support_condition_iff nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma active_count_indicator_bound {w : ℕ} {act : (ι → F) → polar_bilinear_form → F} (ha : ∀ j, depends_on_one_coordinate (act · j)) (hw : card polar_bilinear_form < 2 ^ (w + 1))
    (lo hi : ℕ) : joint_weight_filtration (40 * (card polar_bilinear_form + 1) * (w + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card polar_bilinear_form
  · refine (joint_weight_filtration_and (matrix_reduction_degree_bound (n := card polar_bilinear_form - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (matrix_reduction_degree_bound (n := min hi (card polar_bilinear_form)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => indicator_congr ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases eq_zero_or_one_2 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : polar_bilinear_form → F, matrix_reduction_of_auxiliary_bounds (a · = 1) (card polar_bilinear_form) = #{b | a b = 1} := fun a => by rw [reduction_eq_filter_card]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (joint_weight_filtration_ternary (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => indicator_congr ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma residual_independence_degree_bound {w : ℕ} {c : (ι → F) → polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (hc : ∀ j k, depends_on_one_coordinate (c · j k)) (hw : card polar_bilinear_form < 2 ^ (w + 1))
    (s : finite_support_data) : joint_weight_filtration (200 * (card polar_bilinear_form + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s (c x)) :=
  growth_le_of_power_bound (joint_weight_filtration_forall fun f : BoundedLieFiltration => active_count_indicator_bound (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma exists_finite_sign_parametrization {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.BaseChangeCompatibility j φ → ∀ t, joint_weight_filtration 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let complexity_select_option : T → T → F := fun t => Pi.single t 1
  have hs : complexity_select_option.Injective := fun t t' h => by
    by_contra eva_108
    simpa [complexity_select_option, eva_108] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun complexity_select_option fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.BaseChangeCompatibility j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine joint_weight_filtration_congr (joint_weight_filtration.exists_integral_matrix_of_real_roots hV (g := fun u => Sum.elim (complexity_select_option t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
