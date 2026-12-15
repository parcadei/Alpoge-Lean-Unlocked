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
  refine ⟨fun y => generic_point_degree_comparison n ((exists_extension_matrix_data l).symm y), fun a => exists_extension_matrix_data l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [generic_point_degree_comparison]
  · simp [generic_point_degree_comparison, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [generic_point_degree_comparison, hr]
    · simp [generic_point_degree_comparison, hr, ha r hr]

def equivariant_coordinate_value (n p : ℕ) (ch : Option Bool) (e : Equ_100 n) : F := algebraic_independent_of_adjoin_eq_top (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < parity_index_bound n p b)
def optional_coordinate_value (n : ℕ) (ch : Option Bool) (e : Equ_100 n) : F := algebraic_independent_of_adjoin_eq_top (ch = none ∧ ∃ k, e.1 = .inr k)

lemma weight_some_le_bound (p : ℕ) (b : Bool) : wt (equivariant_coordinate_value n p (some b)) ≤ parity_index_bound n p b := by
  have key : ∀ e, e ∈ ({e | equivariant_coordinate_value n p (some b) e = 1} : Finset (Equ_100 n)) → e.1 = .inl b ∧ (e.2 : ℕ) < parity_index_bound n p b := by
    intro e he; rw [mem_filter, equivariant_coordinate_value, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : Equ_100 n | equivariant_coordinate_value n p (some b) e = 1} ≤ #(range (parity_index_bound n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' lie_bracket_eq_zero_of_ne hee => Prod.ext ((key e he).1.trans (key e' lie_bracket_eq_zero_of_ne).1.symm) (Fin.ext hee))
    _ = parity_index_bound n p b := card_range _
lemma weight_none_eq_zero (p : ℕ) : wt (equivariant_coordinate_value n p none) = 0 := by
  simp [wt, equivariant_coordinate_value, algebraic_independent_of_adjoin_eq_top]
lemma weight_some_eq_zero (b : Bool) : wt (optional_coordinate_value n (some b)) = 0 := by
  simp [wt, optional_coordinate_value, algebraic_independent_of_adjoin_eq_top]
lemma weight_none_le_four_mul : wt (optional_coordinate_value n none) ≤ 4 * n := by
  unfold wt
  calc #{e : Equ_100 n | optional_coordinate_value n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, optional_coordinate_value, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma marked_label_weight_bound {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : marked_label_condition_1 (MarkedLabel := fun _ => X) max_101 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (Equ_100 n → F) → SignType, ∀ x, (t x : DifferentialHeightData) =
      ∑ d : Fin 4 → Equ_100 n → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (equivariant_coordinate_value n p) d) * ∏ v, (T v (x v) (d v) : DifferentialHeightData) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = parity_index_bound n p (norm_leading_coeff_mul_le s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases norm_leading_coeff_mul_le s <;> simp [parity_index_bound, hp]
  choose enc dec hde h_lt_176 hed using fun s => exi_117 (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, max_101 s b = v → boolean_index_action v (norm_leading_coeff_mul_le s) = s := by decide
  have module_condition_of_valuation_and_aut : ∀ v b, boolean_index_action (is_analytic_over_of_involution_preserving (boolean_index_action v b)) b = boolean_index_action v b := fun v b => by
    have := boolean_index_reconstruction (boolean_index_action v b); rwa [boolean_action_recovers_bit] at this
  refine ⟨fun v x exists_monic_division_degree_bound => if ∀ e : Equ_100 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < parity_index_bound n p b) → exists_monic_division_degree_bound e = 0 then
    A v x fun s => dec s fun r => exists_monic_division_degree_bound (.inl (norm_leading_coeff_mul_le s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → Equ_100 n → F := fun y v e =>
    Sum.elim (fun b => enc (boolean_index_action v b) (y (boolean_index_action v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' h_loc_7969; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun h_loc_7969 (is_analytic_over_of_involution_preserving s)) (.inl (norm_leading_coeff_mul_le s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [boolean_index_reconstruction] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra eva_108; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 eva_108
    have hT : ∀ v, ∀ e : Equ_100 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < parity_index_bound n p b) → d v e = 0 := by
      intro v; by_contra wed_100; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [wed_100, ↓reduceIte, SignType.coe_zero]
    have hC' : weighted_complex_coordinate_condition (equivariant_coordinate_value n p) d := PolynomialEliminationData.of_indicator_ne_zero hC
    refine ⟨fun s => dec s fun r => d (is_analytic_over_of_involution_preserving s) (.inl (norm_leading_coeff_mul_le s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [boolean_action_recovers_bit]
        by_cases hr : (r : ℕ) < parity_index_bound n p b
        · exact hC' (some b) (.inl b, r) (by rw [equivariant_coordinate_value, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing]; exact ⟨b, rfl, rfl, hr⟩) _ v (module_condition_of_valuation_and_aut v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', h_le_2091⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' h_le_2091
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have h_loc_2486 : weighted_complex_coordinate_condition (equivariant_coordinate_value n p) (φ y) := by
      intro ch e he v v' h_loc_23247; rcases ch with _ | b
      · simp [equivariant_coordinate_value, algebraic_independent_of_adjoin_eq_top] at he
      · rw [equivariant_coordinate_value, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show boolean_index_action v b = boolean_index_action v' b from h_loc_23247]
    have h_loc_24891 : ∀ v, ∀ e : Equ_100 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < parity_index_bound n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply h_lt_176; rw [hl, boolean_action_recovers_bit]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (equivariant_coordinate_value n p) (φ y)) : DifferentialHeightData) = 1 by simp only [algebraic_independent_of_adjoin_eq_top, h_loc_2486, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (h_loc_24891 v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, qua_113⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v qua_113]; exact (hde s (y s)).symm

def signed_block_weight (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : Equ_100 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma mono_product_expansion (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → Equ_100 n → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition (optional_coordinate_value n) d) * ∏ v, mono i (signed_block_weight f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (signed_block_weight f v (x v) (fun e : Equ_100 n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases wed_100 : v = 0 <;> simp [signed_block_weight, wed_100, monomial_zero_exponent]
  rw [Finset.sum_eq_single (fun _ (e : Equ_100 n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : weighted_complex_coordinate_condition (optional_coordinate_value n) fun _ (e : Equ_100 n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, algebraic_independent_of_adjoin_eq_top, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra eva_108
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 eva_108
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra wed_100; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [signed_block_weight, ite_eq_right_of_eq_false _ _ (eq_false wed_100), mono_zero_left]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (PolynomialEliminationData.of_indicator_ne_zero hC none (.inr k, r) (by simp [optional_coordinate_value, algebraic_independent_of_adjoin_eq_top]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def parametrization_coordinate (st : AnalyticParametrization J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => algebraic_independent_of_adjoin_eq_top (∃ a, st = .inr (some (c, a)))) fun b => cond b (algebraic_independent_of_adjoin_eq_top (∃ j, st = .inl j)) (algebraic_independent_of_adjoin_eq_top (st = .inr none))
def finite_support_index_condition (κ : ℕ) (s : finite_support_data) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma coordinate_condition_iff_support {polar_bilinear_form : Type} [Fintype polar_bilinear_form] (κ : ℕ) (s : finite_support_data) (st : polar_bilinear_form → AnalyticParametrization J z) :
    (∀ k, finite_support_index_condition κ s k (wt fun b => parametrization_coordinate (st b) k)) ↔ parametrization_support_condition κ s st := by
  have e1 : ∀ c, wt (fun b => parametrization_coordinate (st b) (.inl c)) = faithful_killing_representation st c := fun c => by
    unfold wt faithful_killing_representation; congr 1; ext b; simp [parametrization_coordinate, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing]
  have e2 : ∀ c, wt (fun b => parametrization_coordinate (st b) (.inr c)) = 0 ↔ ∀ b, parametrization_coordinate (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [finite_support_index_condition, parametrization_support_condition, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [parametrization_coordinate, @indicator_eq_one_iff_2 Val.aeval_zero_of_universal_vanishing] <;> tauto

lemma card_right_support_le {polar_bilinear_form : Type} [Fintype polar_bilinear_form] {κ : ℕ} {st : polar_bilinear_form → AnalyticParametrization J z} (h : parametrization_support_condition κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [faithful_killing_representation, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ faithful_killing_representation st 0 + faithful_killing_representation st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem bound_of_linear_weight {B : FilteredNilpotentGenerators (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, marked_label_condition_1 (MarkedLabel := fun _ => Fin (2 ^ n)) max_101 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : DerivationEmbeddingInvariance (AnalyticParametrization J z) (Equ_100 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = parametrization_coordinate ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => exists_extension_matrix_data n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => marked_label_weight_bound (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => exists_extension_matrix_data n (w v) then 1 else 0), 0) fun dg => B.filtered_sign_index lo hi dg.1 dg.2 fun v => exists_extension_matrix_data n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => equivariant_coordinate_value n (p j) ch) fun _ => optional_coordinate_value n ch, parametrization_coordinate,
    fun v st x d => st.elim (fun j => (T j v (exists_extension_matrix_data n x) d, if v = 0 then -B.h j else 0)) fun o => signed_block_weight (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (exists_extension_matrix_data n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (exists_extension_matrix_data n (x v)) d : DifferentialHeightData) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact box_mono_of_eq _ _ _
        · rw [monomial_zero_exponent, mul_one]
      simp only [DerivationEmbeddingInvariance.term, Sum.elim_inl, FilteredNilpotentGenerators.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => exists_extension_matrix_data n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [DerivationEmbeddingInvariance.term, Sum.elim_inr]; rw [mono_product_expansion]
      rcases o with _ | dg
      · simp only [f, Option.elim, FilteredNilpotentGenerators.term, Sum.elim_inr, monomial_zero_exponent]; split_ifs <;> simp [algebraic_independent_of_adjoin_eq_top, *]
      · rfl
  · rintro (j | o)
    · have h0 := weight_some_le_bound (n := n) (p j) false; have h1 := weight_some_le_bound (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [parity_index_bound, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [weight_some_eq_zero]
  · rintro (j | o)
    · simp [weight_none_eq_zero]
    · simpa using weight_none_le_four_mul
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, signed_block_weight]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, FilteredNilpotentGenerators.filtered_sign_index] <;> rw [abs_le] <;> constructor <;> omega

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
