module

public import P.ArithmeticAction_M54149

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
variable {J ι α : Type}

lemma linear_transform_condition_pi {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, linear_transform_condition A (φ k)) :
    linear_transform_condition (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def exists_fraction_of_adjoin_eq : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => exists_fraction_of_adjoin_eq r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ exists_fraction_of_adjoin_eq r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ exists_fraction_of_adjoin_eq r ((g r)⁻¹ j))
lemma finrank_cast_mono_1 {r r' j} (h : r ≤ r') : exists_fraction_of_adjoin_eq g ty r' j → exists_fraction_of_adjoin_eq g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma linear_transform_condition_pair {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, linear_transform_condition 2 (ty · j)) (r j) :
    linear_transform_condition (2 * 6 ^ r) fun x => (ty x j, exists_fraction_of_adjoin_eq g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).exists_rescaled_parameter_bounds (linear_transform_condition.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).exists_rescaled_parameter_bounds ((i (g r j)).exists_rescaled_parameter_bounds (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def aeval_preserves_congruence (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def height_bound_of_local_estimates (y : J) (r : Fin (D + 1)) : Prop := ty ((aeval_preserves_congruence g D r)⁻¹ y) false ∧ exists_fraction_of_adjoin_eq g ty r ((aeval_preserves_congruence g D r)⁻¹ y) ∧ exists_fraction_of_adjoin_eq g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma exists_fraction_separating_indices {y r r'} (h : height_bound_of_local_estimates g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ exists_fraction_of_adjoin_eq g ty r' y ∧ ¬ exists_fraction_of_adjoin_eq g ty r' ((aeval_preserves_congruence g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [height_bound_of_local_estimates, aeval_preserves_congruence, n, ite_false] at h ⊢
  exact ⟨fun f => (finrank_cast_mono_1 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (finrank_cast_mono_1 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma index_eq_of_inverse_values_eq {y y' r r'} (h : height_bound_of_local_estimates g ty D y r) (h' : height_bound_of_local_estimates g ty D y' r')
    (e : y = y' ∨ (aeval_preserves_congruence g D r)⁻¹ y = (aeval_preserves_congruence g D r')⁻¹ y') : r = r' := by
  have := exists_fraction_separating_indices h (r' := r') (l' := r'.is_le); have := exists_fraction_separating_indices h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma boolean_height_alternative {j r} (l : r ≤ D) (h : ¬ exists_fraction_of_adjoin_eq g ty r j) :
    ∃ s, ty j false ∧ height_bound_of_local_estimates g ty D (aeval_preserves_congruence g D s j) s ∨ ty j true ∧ height_bound_of_local_estimates g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : exists_fraction_of_adjoin_eq g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [height_bound_of_local_estimates, aeval_preserves_congruence, (Nat.lt_of_succ_le l).ne, q, exists_fraction_of_adjoin_eq] at h ⊢; grind⟩
    · exact i (by omega) q
end
def complexity_select_option {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {PrimeAdicLiftingHypotheses : Type} [Fintype PrimeAdicLiftingHypotheses] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : PrimeAdicLiftingHypotheses ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F)

def lie_projection_bound_mono (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def power_series_lift_of_generators (y : J) : Prop := ∃ s, height_bound_of_local_estimates g (lie_projection_bound_mono c) D y s
def frobenius_constant_coeff_compatibility (y : J) : J := if h : power_series_lift_of_generators g D c y then (aeval_preserves_congruence g D h.choose)⁻¹ y else y
def exists_local_analytic_test (b : Bool) (y : J) : Prop := cond b (height_bound_of_local_estimates g (lie_projection_bound_mono c) D y (.last D)) (lie_projection_bound_mono c y true ∧ ¬ ∃ s, height_bound_of_local_estimates g (lie_projection_bound_mono c) D y s)
def exists_product_coeff_of_bounded_degree (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def algebraic_dependence_over_tower (v : J → F) (b : Bool) (y : J) : F :=
  cond b (algebraic_independent_of_adjoin_eq_top (lie_projection_bound_mono c y true) * v y) (complexity_select_option (height_bound_of_local_estimates g (lie_projection_bound_mono c) D y) fun s => v ((aeval_preserves_congruence g D s)⁻¹ y))
def block_mem_lie_algebra_iff (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (algebraic_independent_of_adjoin_eq_top (lie_projection_bound_mono c y true ∨ exists_local_analytic_test g D c true y)) fun i => Fin.cases (motive := fun _ => F) (algebraic_independent_of_adjoin_eq_top (exists_local_analytic_test g D c i.1 y))
    (fun j => if exists_local_analytic_test g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else algebraic_dependence_over_tower g D c (exists_product_coeff_of_bounded_degree e₄ c · j) i.1 y) i.2
def weighted_product_pos_and_bound (n : ℕ) (b : Bool) (y : J) : Fin n → F := valuation_nat_cast_eq_one_of_ne_zero n (exi_111 (exists_local_analytic_test g D c b) y)

variable {g D c}
lemma projection_cases_disjoint {y} (a : lie_projection_bound_mono c y false) : ¬ lie_projection_bound_mono c y true := fun b => by simpa using a.2.symm.trans b.2
lemma frobenius_projection_bound {y} (h : power_series_lift_of_generators g D c y) : lie_projection_bound_mono c (frobenius_constant_coeff_compatibility g D c y) false := by
  simp only [frobenius_constant_coeff_compatibility, dif_pos h]; exact h.choose_spec.1
lemma frobenius_constant_coeff_injective {y z} (h : power_series_lift_of_generators g D c y) (h' : power_series_lift_of_generators g D c z) (e : frobenius_constant_coeff_compatibility g D c y = frobenius_constant_coeff_compatibility g D c z) : y = z := by
  simp only [frobenius_constant_coeff_compatibility, dif_pos h, dif_pos h'] at e
  rw [index_eq_of_inverse_values_eq h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma exists_lift_with_constant_coeff {x} (h : lie_projection_bound_mono c x false) : ∃ y, power_series_lift_of_generators g D c y ∧ frobenius_constant_coeff_compatibility g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, height_bound_of_local_estimates g (lie_projection_bound_mono c) D (aeval_preserves_congruence g D s x) s := by
    by_cases f : exists_fraction_of_adjoin_eq g (lie_projection_bound_mono c) D x
    · exact ⟨.last D, by simp [height_bound_of_local_estimates, aeval_preserves_congruence, h, f]⟩
    · exact (boolean_height_alternative le_rfl f).imp fun s k => (k.resolve_right fun k => projection_cases_disjoint h k.1).2
  have k' : power_series_lift_of_generators g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [frobenius_constant_coeff_compatibility, dif_pos k', index_eq_of_inverse_values_eq k'.choose_spec k (.inl rfl)]; simp⟩
lemma false_branch_evaluation (v : J → F) (y) : algebraic_dependence_over_tower g D c v false y = if power_series_lift_of_generators g D c y then v (frobenius_constant_coeff_compatibility g D c y) else 0 := by
  by_cases h : power_series_lift_of_generators g D c y
  · rw [if_pos h, frobenius_constant_coeff_compatibility, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma true_branch_evaluation (v : J → F) (y) : algebraic_dependence_over_tower g D c v true y = if lie_projection_bound_mono c y true then v y else 0 := by
  by_cases t : lie_projection_bound_mono c y true <;> simp [algebraic_dependence_over_tower, t]
lemma local_test_iff_lift_and_not_bound (y) : exists_local_analytic_test g D c true y ↔ power_series_lift_of_generators g D c y ∧ ¬ lie_projection_bound_mono c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, projection_cases_disjoint (by simpa [aeval_preserves_congruence] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma false_test_iff (y) : exists_local_analytic_test g D c false y ↔ lie_projection_bound_mono c y true ∧ ¬ power_series_lift_of_generators g D c y := .rfl
lemma projection_or_series_lift (ν : Bool → J → Fin n → F) (y) : block_mem_lie_algebra_iff g D e₄ e₅ c ν y none = 1 ↔ lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y :=
  indicator_eq_one_iff_2.trans (by rw [local_test_iff_lift_and_not_bound]; tauto)

structure MatchingConditions (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (μ : J → J) : Prop where
  bool_pair_map : ∀ y, c (y, .inl true) = 1 → compatible_rows (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, compatible_rows (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_matching_of_lifting (h : lifting_coefficient_condition fun j k => c (j, k)) : ∃ μ, MatchingConditions c μ := by
  choose! μ m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply using h
  exact ⟨μ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩

namespace MatchingConditions
variable {μ : J → J} (h : MatchingConditions c μ)
include h
lemma lie_projection_bound_flip {y b} (a : lie_projection_bound_mono c y b) : lie_projection_bound_mono c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.bool_pair_map y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma exists_coordinate_index {y b} (z) (a : lie_projection_bound_mono c y b) (a' : lie_projection_bound_mono c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.bool_pair_map y a.1).2.2⟩
lemma exi_104 {y b} (a : lie_projection_bound_mono c y b) : μ (μ y) = y :=
  ((h.exists_coordinate_index _ (h.lie_projection_bound_flip a) (by simpa)).1 fun j => ((h.exists_coordinate_index _ a (h.lie_projection_bound_flip a)).2 rfl j).symm).symm
lemma elliptic_relation_descent (b) : #{y | lie_projection_bound_mono c y b} ≤ #{y | lie_projection_bound_mono c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.lie_projection_bound_flip (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.exi_104 (y := y) (b := b) (by simpa using a), e, h.exi_104 (b := b) (by simpa using a')]
lemma card_analytic_tests_eq : #{y | exists_local_analytic_test g D c true y} = #{y | exists_local_analytic_test g D c false y} := by
  have a : #{y | power_series_lift_of_generators g D c y} = #{y | lie_projection_bound_mono c y false} := card_bij (fun y _ => frobenius_constant_coeff_compatibility g D c y)
    (by simpa using fun y => frobenius_projection_bound) (by simpa using fun y h z => frobenius_constant_coeff_injective h) (by simpa using fun y => exists_lift_with_constant_coeff)
  have b := card_filter_add_card_filter_not (s := {y | power_series_lift_of_generators g D c y}) (lie_projection_bound_mono c · true)
  have b' := card_filter_add_card_filter_not (s := {y | lie_projection_bound_mono c y true}) (power_series_lift_of_generators g D c)
  have := h.elliptic_relation_descent true; have := h.elliptic_relation_descent false
  simp only [filter_filter, local_test_iff_lift_and_not_bound, false_test_iff, and_comm (a := power_series_lift_of_generators g D c _) (b := lie_projection_bound_mono c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma integral_coordinate_specialization {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | exists_local_analytic_test g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.card_analytic_tests_eq ▸ H)
  have a : height_bound_of_local_estimates .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [height_bound_of_local_estimates, aeval_preserves_congruence, Fin.val_last, ite_true] at a
  refine (finrank_cast_mono_1 _ _ hi a.2.1).2.1 ⟨a.1, b.1, finrank_cast_mono_1 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := boolean_height_alternative le_rfl f
  exact f.elim (fun f => projection_cases_disjoint f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma block_weight_le (ν : Bool → J → Fin n → F) :
    2 * wt (block_mem_lie_algebra_iff g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | exists_local_analytic_test g D c true y} := by
  have a : wt (block_mem_lie_algebra_iff g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((indicator_eq_one_iff_2.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | lie_projection_bound_mono c y true} {y | exists_local_analytic_test g D c true y})
  have b : #{y | lie_projection_bound_mono c y true} + #{y | lie_projection_bound_mono c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => projection_cases_disjoint b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.elliptic_relation_descent true
  simp only [Bool.not_true] at this
  omega

def permutation_coefficient_relation (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (μ : J → J) (y z : J) : Prop :=
  power_series_lift_of_generators g D c y ∧ z = μ (frobenius_constant_coeff_compatibility g D c y) ∨ ¬ power_series_lift_of_generators g D c y ∧ ¬ lie_projection_bound_mono c z true ∧ exi_111 (exists_local_analytic_test g D c false) y = exi_111 (exists_local_analytic_test g D c true) z
lemma block_eq_of_projection (hk : card J < 2 ^ n) {y z} (a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y) (b : lie_projection_bound_mono c z true ∨ power_series_lift_of_generators g D c z) :
    (∀ i, block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n) y (some (false, i)) = block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n) z (some (true, i))) ↔
      permutation_coefficient_relation g D c μ y z := by
  have v : ∀ S j, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero n (exi_111 S j)) = exi_111 (J := J) S j := fun S j => decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt hk)
  simp only [permutation_coefficient_relation, block_mem_lie_algebra_iff, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, false_branch_evaluation, true_branch_evaluation,
    local_test_iff_lift_and_not_bound, false_test_iff]
  have := fun k : power_series_lift_of_generators g D c y => h.lie_projection_bound_flip (frobenius_projection_bound k)
  have := fun k : power_series_lift_of_generators g D c y => h.exists_coordinate_index z (frobenius_projection_bound k)
  by_cases p : power_series_lift_of_generators g D c y <;> by_cases p' : lie_projection_bound_mono c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, exists_product_coeff_of_bounded_degree, ext_derivation_quotient, weighted_product_pos_and_bound, ← funext_iff (β := fun _ : Fin n => F), ← binary_encoding_injective.eq_iff, v] <;> grind

theorem exists_perm_iff_constant_on_classes (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, IndexedClassPresentation (block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, compatible_rows (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, algebraic_dependence_over_tower g D c v false y = algebraic_dependence_over_tower g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y) =>
    show ∃ z, (lie_projection_bound_mono c z true ∨ power_series_lift_of_generators g D c z) ∧ permutation_coefficient_relation g D c μ y z from by
      by_cases p : power_series_lift_of_generators g D c y
      · exact ⟨_, .inl (h.lie_projection_bound_flip (frobenius_projection_bound p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := exists_index_of_rank_lt_card (S := exists_local_analytic_test g D c true)
          ((submodule_indices_lt ((false_test_iff y).2 ⟨by tauto, p⟩)).trans_eq h.card_analytic_tests_eq.symm)
        exact ⟨z, .inr ((local_test_iff_lift_and_not_bound z).1 b).1, .inr ⟨p, ((local_test_iff_lift_and_not_bound z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : power_series_lift_of_generators g D c y) => h.lie_projection_bound_flip (frobenius_projection_bound k)
  have matrix_submodule_bound_combined := fun y (k : power_series_lift_of_generators g D c y) => h.exi_104 (frobenius_projection_bound k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y then π y else y :=
    ⟨.ofBijective (fun y => if lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := frobenius_constant_coeff_injective (g := g) (D := D) (c := c) (y := y) (z := z)
        have := false_test_iff (g := g) (D := D) (c := c) y; have := false_test_iff (g := g) (D := D) (c := c) z
        have := matrix_submodule_bound_combined y; have := matrix_submodule_bound_combined z; have := index_eq_of_minor_eq (S := exists_local_analytic_test g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold permutation_coefficient_relation at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (projection_or_series_lift e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [projection_or_series_lift] at a b
    have := p1 y a; have := p2 y a; have := index_eq_of_minor_eq (S := exists_local_analytic_test g D c true) (i := z) (j := π y)
    have := local_test_iff_lift_and_not_bound (g := g) (D := D) (c := c) z; have := local_test_iff_lift_and_not_bound (g := g) (D := D) (c := c) (π y)
    rw [h.block_eq_of_projection e₄ e₅ hk a b, hπ, if_pos a]; unfold permutation_coefficient_relation at *; grind
  simp only [false_branch_evaluation, true_branch_evaluation, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : power_series_lift_of_generators g D c y => H _ _ (h.bool_pair_map _ (frobenius_projection_bound k).1)
    unfold permutation_coefficient_relation at *; grind
  have k : ∀ y, lie_projection_bound_mono c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := exists_lift_with_constant_coeff (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold permutation_coefficient_relation at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.lie_projection_bound_flip (b := true) ⟨t.1, by simp [b]⟩), h.exi_104 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end MatchingConditions

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
