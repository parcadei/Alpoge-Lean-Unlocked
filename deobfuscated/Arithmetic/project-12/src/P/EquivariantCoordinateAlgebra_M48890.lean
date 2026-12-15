module

public import P.ExistsAlgClosedValuationExtension_M76089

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

namespace indexed_series_transform
variable {n J z : ℕ}

def exists_extension_matrix_data (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev Equ_100 (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def parity_index_bound (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma exi_117 {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => generic_point_degree_comparison n ((exists_extension_matrix_data l).symm y), fun a => exists_extension_matrix_data l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [generic_point_degree_comparison]
  · by_cases hr : r < l
    · simp [generic_point_degree_comparison, hr]
    · simp [generic_point_degree_comparison, hr, ha r hr]

def equivariant_coordinate_value (n p : ℕ) (ch : Option Bool) (e : Equ_100 n) : F := algebraic_independent_of_adjoin_eq_top (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < parity_index_bound n p b)
def optional_coordinate_value (n : ℕ) (ch : Option Bool) (e : Equ_100 n) : F := algebraic_independent_of_adjoin_eq_top (ch = none ∧ ∃ k, e.1 = .inr k)

lemma weight_some_le_bound (p : ℕ) (b : Bool) : wt (equivariant_coordinate_value n p (some b)) ≤ parity_index_bound n p b := by
  refine (card_le_card_of_injOn (t := range (parity_index_bound n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' lie_bracket_eq_zero_of_ne k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, shifted_commutator_sandwich_eq_zero, -⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, mul_106, -⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 (mem_filter.1 lie_bracket_eq_zero_of_ne).2
    exact Prod.ext (shifted_commutator_sandwich_eq_zero.trans mul_106.symm) (Fin.ext k)
lemma weight_none_eq_zero (p : ℕ) : wt (equivariant_coordinate_value n p none) = 0 := by simp [wt, equivariant_coordinate_value]
lemma weight_some_eq_zero (b : Bool) : wt (optional_coordinate_value n (some b)) = 0 := by simp [wt, optional_coordinate_value]
lemma weight_none_le_four_mul : wt (optional_coordinate_value n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' lie_bracket_eq_zero_of_ne k => ?_).trans_eq (by simp)
  obtain ⟨-, a, shifted_commutator_sandwich_eq_zero⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 (mem_filter.1 he).2
  obtain ⟨-, b, mul_106⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 (mem_filter.1 lie_bracket_eq_zero_of_ne).2
  simp only [shifted_commutator_sandwich_eq_zero, mul_106, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [shifted_commutator_sandwich_eq_zero, mul_106, k.1]) k.2

lemma marked_label_weight_bound {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : marked_label_condition_1 (MarkedLabel := fun _ => X) max_101 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (Equ_100 n → F) → SignType, ∀ x, (t x : DifferentialHeightData) =
      ∑ d : Fin 4 → Equ_100 n → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (equivariant_coordinate_value n p) d) * ∏ v, (T v (x v) (d v) : DifferentialHeightData) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have h_diff_61 : ∀ s, ld s = parity_index_bound n p (norm_leading_coeff_mul_le s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 spe_100 using fun s => exi_117 (n := n) (l := ld s) (by
    rw [h_diff_61]; cases norm_leading_coeff_mul_le s <;> simp [parity_index_bound, hp])
  let auxiliary_form_bound : Equ_100 n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < parity_index_bound n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, auxiliary_form_bound e → d e = 0 then A v x fun s => dec s fun r => d (.inl (norm_leading_coeff_mul_le s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : DifferentialHeightData) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : DifferentialHeightData) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (boolean_index_action v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, boolean_index_reconstruction] using congrFun₂ k (is_analytic_over_of_involution_preserving s) (.inl (norm_leading_coeff_mul_le s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra eva_108
    have hc := of_indicator_ne_zero (left_ne_zero_of_mul eva_108)
    have hz : ∀ v e, auxiliary_form_bound e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul eva_108) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (is_analytic_over_of_involution_preserving s) (.inl (norm_leading_coeff_mul_le s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (is_analytic_over_of_involution_preserving s) (.inl (norm_leading_coeff_mul_le s), r)) s = fun r => d (is_analytic_over_of_involution_preserving s) (.inl (norm_leading_coeff_mul_le s), r) :=
      fun s => spe_100 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← h_diff_61])
    simp only [Sum.elim_inl, k, boolean_action_recovers_bit]
    by_cases hr : r < parity_index_bound n p b
    · refine hc (some b) _ (indicator_eq_one_of_true ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := boolean_index_reconstruction (boolean_index_action v b)
      rwa [boolean_action_recovers_bit] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [indicator_eq_one_of_true, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (boolean_index_action v (norm_leading_coeff_mul_le s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, max_101 s b = v) → boolean_index_action v (norm_leading_coeff_mul_le s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [h_diff_61, boolean_action_recovers_bit]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing _).1 hm
      exact congrArg (H y · r) hl

def signed_block_weight (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : Equ_100 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma mono_product_expansion (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → Equ_100 n → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (optional_coordinate_value n) d) * ∏ v, mono i (signed_block_weight f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [indicator_eq_one_of_true, one_mul]
    · simp [signed_block_weight, Fin.prod_univ_four, monomial_zero_exponent]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra eva_108
    have hc := of_indicator_ne_zero (left_ne_zero_of_mul eva_108)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul eva_108) v (mem_univ _)
    simp only [signed_block_weight, mono_ite_zero] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (of_indicator_ne_zero (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (indicator_eq_one_of_true ⟨rfl, k, rfl⟩) v k trivial).trans ((of_indicator_ne_zero (left_ne_zero_of_mul (hz k))).2 r)

def parametrization_coordinate (st : AnalyticParametrization J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => algebraic_independent_of_adjoin_eq_top (∃ a, st = .inr (some (c, a)))) fun b => cond b (algebraic_independent_of_adjoin_eq_top (∃ j, st = .inl j)) (algebraic_independent_of_adjoin_eq_top (st = .inr none))
def finite_support_index_condition (κ : ℕ) (s : finite_support_data) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma coordinate_condition_iff_support {polar_bilinear_form : Type} [Fintype polar_bilinear_form] (κ : ℕ) (s : finite_support_data) (st : polar_bilinear_form → AnalyticParametrization J z) :
    (∀ k, finite_support_index_condition κ s k (wt fun b => parametrization_coordinate (st b) k)) ↔ parametrization_support_condition κ s st := by
  have h1 : ∀ c, (wt fun b => parametrization_coordinate (st b) (.inl c)) = faithful_killing_representation st c := fun c => by
    simp only [wt, faithful_killing_representation, parametrization_coordinate, Sum.elim_inl, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing]
  have h2 : (wt fun b => parametrization_coordinate (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, parametrization_coordinate, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing]
  have h3 : (wt fun b => parametrization_coordinate (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, parametrization_coordinate, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing]
  rcases s with _ | _ | _ <;>
    simp only [finite_support_index_condition, parametrization_support_condition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma card_right_support_le {polar_bilinear_form : Type} [Fintype polar_bilinear_form] {κ : ℕ} {st : polar_bilinear_form → AnalyticParametrization J z} (h : parametrization_support_condition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold faithful_killing_representation at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have abv_100 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e abv_100
  · fin_cases c <;> simp_all

theorem bound_of_linear_weight {B : FilteredNilpotentGenerators (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, marked_label_condition_1 (MarkedLabel := fun _ => Fin (2 ^ n)) max_101 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : DerivationEmbeddingInvariance (AnalyticParametrization J z) (Equ_100 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = parametrization_coordinate ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => exists_extension_matrix_data n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => marked_label_weight_bound (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => exists_extension_matrix_data n (x v) then (1, 0) else (0, 0)) fun d => B.filtered_sign_index lo hi d.1 d.2 fun v => exists_extension_matrix_data n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, FilteredNilpotentGenerators.filtered_sign_index, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => equivariant_coordinate_value n (p j)) fun _ => optional_coordinate_value n, parametrization_coordinate, fun v => Sum.elim
    (fun j x d => (T j v (exists_extension_matrix_data n x) d, if v = 0 then -B.h j else 0)) fun o => signed_block_weight (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [DerivationEmbeddingInvariance.term, FilteredNilpotentGenerators.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [box_mono_of_eq i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, monomial_zero_exponent]
    · refine (mono_product_expansion i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_ite_zero ..).trans (by rw [monomial_zero_exponent]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (weight_some_le_bound _ false) (weight_some_le_bound _ true)).trans (by simp only [parity_index_bound, cond]; omega)
    · simp [weight_some_eq_zero]
  · rintro (j | o)
    · exact (weight_none_eq_zero _).le
    · exact weight_none_le_four_mul
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, signed_block_weight]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
