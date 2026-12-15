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
  unfold linear_transform_condition at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def exists_fraction_of_adjoin_eq : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => exists_fraction_of_adjoin_eq r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ exists_fraction_of_adjoin_eq r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ exists_fraction_of_adjoin_eq r ((g r)⁻¹ j))
lemma finrank_cast_mono_1 {r r' j} (h : r ≤ r') : exists_fraction_of_adjoin_eq g ty r' j → exists_fraction_of_adjoin_eq g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma linear_transform_condition_pair {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, linear_transform_condition 2 (ty · j)) (r j) :
    linear_transform_condition (2 * 6 ^ r) fun x => (ty x j, exists_fraction_of_adjoin_eq g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).exists_rescaled_parameter_bounds (linear_transform_condition.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).exists_rescaled_parameter_bounds ((ih (g r j)).exists_rescaled_parameter_bounds (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def aeval_preserves_congruence (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def height_bound_of_local_estimates (y : J) (r : Fin (D + 1)) : Prop := ty ((aeval_preserves_congruence g D r)⁻¹ y) false ∧ exists_fraction_of_adjoin_eq g ty r ((aeval_preserves_congruence g D r)⁻¹ y) ∧
    exists_fraction_of_adjoin_eq g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma exists_fraction_separating_indices {y r r'} (h : height_bound_of_local_estimates g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ exists_fraction_of_adjoin_eq g ty r' y ∧ ¬ exists_fraction_of_adjoin_eq g ty r' ((aeval_preserves_congruence g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : aeval_preserves_congruence g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (finrank_cast_mono_1 g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (finrank_cast_mono_1 g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma index_eq_of_inverse_values_eq {y y' r r'} (h : height_bound_of_local_estimates g ty D y r) (h' : height_bound_of_local_estimates g ty D y' r')
    (e : y = y' ∨ (aeval_preserves_congruence g D r)⁻¹ y = (aeval_preserves_congruence g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := exists_fraction_separating_indices h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := exists_fraction_separating_indices h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma boolean_height_alternative {j r} (l : r ≤ D) (h : ¬ exists_fraction_of_adjoin_eq g ty r j) :
    ∃ s, ty j false ∧ height_bound_of_local_estimates g ty D (aeval_preserves_congruence g D s j) s ∨ ty j true ∧ height_bound_of_local_estimates g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : exists_fraction_of_adjoin_eq g ty r j
    · have hs : r < D + 1 := by omega
      have e : aeval_preserves_congruence g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold height_bound_of_local_estimates; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold height_bound_of_local_estimates; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def complexity_select_option {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {PrimeAdicLiftingHypotheses : Type} [Fintype PrimeAdicLiftingHypotheses] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : PrimeAdicLiftingHypotheses ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F)

def lie_projection_bound_mono (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def power_series_lift_of_generators (y : J) : Prop := ∃ s, height_bound_of_local_estimates g (lie_projection_bound_mono c) D y s
def frobenius_constant_coeff_compatibility (y : J) : J := if h : power_series_lift_of_generators g D c y then (aeval_preserves_congruence g D h.choose)⁻¹ y else y
def exists_local_analytic_test (b : Bool) (y : J) : Prop := cond b (height_bound_of_local_estimates g (lie_projection_bound_mono c) D y (.last D)) (lie_projection_bound_mono c y true ∧ ¬ ∃ s, height_bound_of_local_estimates g
    (lie_projection_bound_mono c) D y s)
def exists_product_coeff_of_bounded_degree (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def algebraic_dependence_over_tower (v : J → F) (b : Bool) (y : J) : F :=
  cond b (algebraic_independent_of_adjoin_eq_top (lie_projection_bound_mono c y true) * v y) (complexity_select_option (height_bound_of_local_estimates g (lie_projection_bound_mono c) D y) fun s => v ((aeval_preserves_congruence g D s)⁻¹ y))
def block_mem_lie_algebra_iff (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (algebraic_independent_of_adjoin_eq_top (lie_projection_bound_mono c y true ∨ exists_local_analytic_test g D c true y)) fun i => Fin.cases (motive := fun _ => F) (algebraic_independent_of_adjoin_eq_top (exists_local_analytic_test g
      D c i.1 y))
    (fun j => if exists_local_analytic_test g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else algebraic_dependence_over_tower g D c (exists_product_coeff_of_bounded_degree e₄ c · j)
        i.1 y) i.2
def weighted_product_pos_and_bound (n : ℕ) (b : Bool) (y : J) : Fin n → F := valuation_nat_cast_eq_one_of_ne_zero n (exi_111 (exists_local_analytic_test g D c b) y)

variable {g D c}
lemma projection_cases_disjoint {y} (a : lie_projection_bound_mono c y false) : ¬ lie_projection_bound_mono c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma frobenius_projection_bound {y} (h : power_series_lift_of_generators g D c y) : lie_projection_bound_mono c (frobenius_constant_coeff_compatibility g D c y) false := by
  unfold frobenius_constant_coeff_compatibility; rw [dif_pos h]; exact h.choose_spec.1
private lemma frobenius_coeff_eq_inverse {y s} (k : height_bound_of_local_estimates g (lie_projection_bound_mono c) D y s) : power_series_lift_of_generators g D c y ∧ frobenius_constant_coeff_compatibility g D c y = (aeval_preserves_congruence g D s)⁻¹ y := by
  have a : power_series_lift_of_generators g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold frobenius_constant_coeff_compatibility; rw [dif_pos a, index_eq_of_inverse_values_eq a.choose_spec k (.inl rfl)]
lemma frobenius_constant_coeff_injective {y z} (h : power_series_lift_of_generators g D c y) (h' : power_series_lift_of_generators g D c z) (e : frobenius_constant_coeff_compatibility g D c y = frobenius_constant_coeff_compatibility g D c z) : y = z := by
  rw [(frobenius_coeff_eq_inverse h.choose_spec).2, (frobenius_coeff_eq_inverse h'.choose_spec).2] at e
  have s := index_eq_of_inverse_values_eq h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma exists_lift_with_constant_coeff {x} (h : lie_projection_bound_mono c x false) : ∃ y, power_series_lift_of_generators g D c y ∧ frobenius_constant_coeff_compatibility g D c y = x := by
  by_cases k : exists_fraction_of_adjoin_eq g (lie_projection_bound_mono c) D x
  · have hx : height_bound_of_local_estimates g (lie_projection_bound_mono c) D x (.last D) :=
      ⟨by simpa [aeval_preserves_congruence] using h, by simpa [aeval_preserves_congruence] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (frobenius_coeff_eq_inverse hx).1, (frobenius_coeff_eq_inverse hx).2.trans (by simp [aeval_preserves_congruence])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := boolean_height_alternative le_rfl k
    · exact ⟨_, (frobenius_coeff_eq_inverse t).1, (frobenius_coeff_eq_inverse t).2.trans (by simp)⟩
    · exact (projection_cases_disjoint h t).elim
lemma false_branch_evaluation (v : J → F) (y) : algebraic_dependence_over_tower g D c v false y = if power_series_lift_of_generators g D c y then v (frobenius_constant_coeff_compatibility g D c y) else 0 :=
    by
  by_cases k : ∃ s, height_bound_of_local_estimates g (lie_projection_bound_mono c) D y s <;> simp [algebraic_dependence_over_tower, complexity_select_option, frobenius_constant_coeff_compatibility, power_series_lift_of_generators, k]
lemma true_branch_evaluation (v : J → F) (y) : algebraic_dependence_over_tower g D c v true y = if lie_projection_bound_mono c y true then v y else 0 := by
  by_cases k : lie_projection_bound_mono c y true <;> simp [algebraic_dependence_over_tower, algebraic_independent_of_adjoin_eq_top, k]
lemma local_test_iff_lift_and_not_bound (y) : exists_local_analytic_test g D c true y ↔ power_series_lift_of_generators g D c y ∧ ¬ lie_projection_bound_mono c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, projection_cases_disjoint (by simpa [aeval_preserves_congruence] using (k : height_bound_of_local_estimates g (lie_projection_bound_mono c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma false_test_iff (y) : exists_local_analytic_test g D c false y ↔ lie_projection_bound_mono c y true ∧ ¬ power_series_lift_of_generators g D c y := Iff.rfl
lemma projection_or_series_lift (ν : Bool → J → Fin n → F) (y) : block_mem_lie_algebra_iff g D e₄ e₅ c ν y none = 1 ↔ lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c
    y := by
  rw [show block_mem_lie_algebra_iff g D e₄ e₅ c ν y none = algebraic_independent_of_adjoin_eq_top (lie_projection_bound_mono c y true ∨ exists_local_analytic_test g D c true y) from rfl, indicator_eq_one_iff_2,
    local_test_iff_lift_and_not_bound]
  tauto

structure MatchingConditions (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (μ : J → J) : Prop where
  bool_pair_map : ∀ y, c (y, .inl true) = 1 → compatible_rows (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, compatible_rows (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_matching_of_lifting (h : lifting_coefficient_condition fun j k => c (j, k)) : ∃ μ, MatchingConditions c μ := by
  unfold lifting_coefficient_condition at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace MatchingConditions
variable {μ : J → J} (h : MatchingConditions c μ)
include h
lemma lie_projection_bound_flip {y b} (a : lie_projection_bound_mono c y b) : lie_projection_bound_mono c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.bool_pair_map y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma exists_coordinate_index {y b} (z) (a : lie_projection_bound_mono c y b) (a' : lie_projection_bound_mono c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.bool_pair_map y a.1).2.2⟩
lemma exi_104 {y b} (a : lie_projection_bound_mono c y b) : μ (μ y) = y :=
    ((h.exists_coordinate_index y (h.lie_projection_bound_flip a) (by simpa using a)).1 fun i => ((h.bool_pair_map y a.1).2.2 i).symm).symm
lemma elliptic_relation_descent (b) : #{y | lie_projection_bound_mono c y b} ≤ #{y | lie_projection_bound_mono c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.lie_projection_bound_flip k)
  fun y k z k' e => by simp at k k'; rw [← h.exi_104 k, e, h.exi_104 k']
lemma card_analytic_tests_eq : #{y | exists_local_analytic_test g D c true y} = #{y | exists_local_analytic_test g D c false y} := by
  have e1 : #{y | power_series_lift_of_generators g D c y} = #{y | lie_projection_bound_mono c y false} :=
    card_bij (fun y _ => frobenius_constant_coeff_compatibility g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact frobenius_projection_bound k)
      (fun y k z k' e => frobenius_constant_coeff_injective (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := exists_lift_with_constant_coeff (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.elliptic_relation_descent false
  have spe_100 := h.elliptic_relation_descent true
  have a1 := card_filter_add_card_filter_not (s := ({y | power_series_lift_of_generators g D c y} : Finset J)) (lie_projection_bound_mono c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | lie_projection_bound_mono c y true} : Finset J)) (power_series_lift_of_generators g D c)
  have a3 : #{y | lie_projection_bound_mono c y true ∧ power_series_lift_of_generators g D c y} = #{y | power_series_lift_of_generators g D c y ∧ lie_projection_bound_mono c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 spe_100
  simp only [local_test_iff_lift_and_not_bound, false_test_iff]
  omega
lemma integral_coordinate_specialization {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | exists_local_analytic_test g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | exists_local_analytic_test g D c false y} := by rwa [← h.card_analytic_tests_eq]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : height_bound_of_local_estimates g (lie_projection_bound_mono c) D a (.last D) := ha
  have fa : exists_fraction_of_adjoin_eq g (lie_projection_bound_mono c) D a := ha'.2.2.1
  have ta : lie_projection_bound_mono c a false := by simpa [aeval_preserves_congruence] using ha'.1
  have fb : exists_fraction_of_adjoin_eq g (lie_projection_bound_mono c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := boolean_height_alternative hr.le n
    · exact projection_cases_disjoint t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (finrank_cast_mono_1 g (lie_projection_bound_mono c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma block_weight_le (ν : Bool → J → Fin n → F) :
    2 * wt (block_mem_lie_algebra_iff g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | exists_local_analytic_test g D c true y}
        := by
  have u : wt (block_mem_lie_algebra_iff g D e₄ e₅ c ν · none) ≤ #{y | lie_projection_bound_mono c y true} + #{y | exists_local_analytic_test g D c true y} := by
    unfold wt; simp only [projection_or_series_lift]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, local_test_iff_lift_and_not_bound] at k ⊢; tauto
  have d : #{y | lie_projection_bound_mono c y true} + #{y | lie_projection_bound_mono c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => projection_cases_disjoint b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.elliptic_relation_descent true
  simp only [Bool.not_true] at this
  omega

def permutation_coefficient_relation (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F) (μ : J → J) (y z : J) : Prop :=
  power_series_lift_of_generators g D c y ∧ z = μ (frobenius_constant_coeff_compatibility g D c y) ∨ ¬ power_series_lift_of_generators g D c y ∧ ¬ lie_projection_bound_mono c z true ∧ exi_111 (exists_local_analytic_test g D c false) y = exi_111 (exists_local_analytic_test
      g D c true) z
lemma block_eq_of_projection (hk : card J < 2 ^ n) {y z} (a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y) (b : lie_projection_bound_mono c z true ∨ power_series_lift_of_generators g D c
    z) :
    (∀ i, block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n) y (some (false, i)) = block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n) z (some
        (true, i))) ↔
      permutation_coefficient_relation g D c μ y z := by
  have r2 : ∀ b' x, exists_local_analytic_test g D c b' x → exi_111 (exists_local_analytic_test g D c b') x < 2 ^ n := fun b' x k =>
    (submodule_indices_lt k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [block_mem_lie_algebra_iff, Option.elim, Fin.cases_zero, Fin.cases_succ, eq_indicator_iff_1, indicator_eq_one_iff_2, false_branch_evaluation,
      true_branch_evaluation, exists_product_coeff_of_bounded_degree]
  by_cases hy : power_series_lift_of_generators g D c y <;> by_cases hz : lie_projection_bound_mono c z true
  · have n1 : ¬ exists_local_analytic_test g D c false y := fun k => k.2 hy
    have power_growth_estimate_of_le_pow : ¬ exists_local_analytic_test g D c true z := fun k => ((local_test_iff_lift_and_not_bound z).1 k).2 hz
    simpa [n1, power_growth_estimate_of_le_pow, hy, hz, ext_derivation_quotient, permutation_coefficient_relation] using h.exists_coordinate_index z (frobenius_projection_bound hy) hz
  · have n1 : ¬ exists_local_analytic_test g D c false y := fun k => k.2 hy
    have hz' : exists_local_analytic_test g D c true z := (local_test_iff_lift_and_not_bound z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.lie_projection_bound_flip (frobenius_projection_bound hy)), k hy]
  · have hy1 : exists_local_analytic_test g D c false y := ⟨a.resolve_right hy, hy⟩
    have power_growth_estimate_of_le_pow : ¬ exists_local_analytic_test g D c true z := fun k => ((local_test_iff_lift_and_not_bound z).1 k).2 hz
    refine iff_of_false (fun k => power_growth_estimate_of_le_pow (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : exists_local_analytic_test g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : exists_local_analytic_test g D c true z := (local_test_iff_lift_and_not_bound z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, ext_derivation_quotient, permutation_coefficient_relation, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg integral_field_realization_norm_of_coords (funext e : weighted_product_pos_and_bound g D c n false y = weighted_product_pos_and_bound g D c n true z)
      simpa only [weighted_product_pos_and_bound, decode_encode_of_lt_two_pow (r2 _ _ hy1), decode_encode_of_lt_two_pow (r2 _ _ hz')] using e'
    · intro e i; simp only [weighted_product_pos_and_bound, e]

theorem exists_perm_iff_constant_on_classes (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, IndexedClassPresentation (block_mem_lie_algebra_iff g D e₄ e₅ c (weighted_product_pos_and_bound g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, compatible_rows (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, algebraic_dependence_over_tower g D c v false y = algebraic_dependence_over_tower g D c v true
        (π y) := by
  have tm : ∀ {x}, lie_projection_bound_mono c x false → lie_projection_bound_mono c (μ x) true := fun k => h.lie_projection_bound_flip k
  have ex : ∀ y, ∃ z, ((lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y) →
      permutation_coefficient_relation g D c μ y z ∧ (lie_projection_bound_mono c z true ∨ power_series_lift_of_generators g D c z)) ∧ (¬(lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y) → z = y) := by
    intro y
    by_cases a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y
    · by_cases hy : power_series_lift_of_generators g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (frobenius_projection_bound hy))⟩, fun k => (k a).elim⟩
      have k : exists_local_analytic_test g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := exists_index_of_rank_lt_card ((submodule_indices_lt k).trans_eq h.card_analytic_tests_eq.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((local_test_iff_lift_and_not_bound z).1 hz).2, e.symm⟩, .inr ((local_test_iff_lift_and_not_bound z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa definable_of_prime_presentations using ex
  have exists_support_pairing : ∀ {y}, power_series_lift_of_generators g D c y → f y = μ (frobenius_constant_coeff_compatibility g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (lie_projection_bound_mono c z true ∨ power_series_lift_of_generators g D c z) → (lie_projection_bound_mono c z' true ∨ power_series_lift_of_generators g D c z') →
      permutation_coefficient_relation g D c μ y z → permutation_coefficient_relation g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, index_eq_of_minor_eq ((local_test_iff_lift_and_not_bound z).2 ⟨b.resolve_left hz, hz⟩)
      ((local_test_iff_lift_and_not_bound z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have group_action_of_lie_data : Function.Injective f := by
    intro y y' e
    by_cases a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y <;> by_cases a' : lie_projection_bound_mono c y' true ∨ power_series_lift_of_generators g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨power_growth_estimate_of_le_pow, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases power_growth_estimate_of_le_pow with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply frobenius_constant_coeff_injective hy hy'
        rw [← h.exi_104 (frobenius_projection_bound hy), ← e1, e2, h.exi_104 (frobenius_projection_bound hy')]
      · exact (hz' (e1 ▸ tm (frobenius_projection_bound hy))).elim
      · exact (hz (e2 ▸ tm (frobenius_projection_bound hy'))).elim
      · exact index_eq_of_minor_eq (⟨a.resolve_right hy, hy⟩ : exists_local_analytic_test g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : exists_local_analytic_test g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (definable_of_prime_presentations y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (definable_of_prime_presentations y a) ▸ (fa y' a').2)).elim
    · exact (definable_of_prime_presentations y a).symm.trans (e.trans (definable_of_prime_presentations y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 group_action_of_lie_data),
    ⟨fun y k => definable_of_prime_presentations y (mt (projection_or_series_lift e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (projection_or_series_lift e₄ e₅ _ y).1 a
    have b' := (projection_or_series_lift e₄ e₅ _ z).1 b
    rw [h.block_eq_of_projection e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [false_branch_evaluation, true_branch_evaluation, Equiv.ofBijective_apply]
  constructor
  · intro wed_100 y
    by_cases hy : power_series_lift_of_generators g D c y
    · rw [if_pos hy, exists_support_pairing hy, if_pos (tm (frobenius_projection_bound hy))]; exact wed_100 _ _ (h.bool_pair_map _ (frobenius_projection_bound hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : lie_projection_bound_mono c y true ∨ power_series_lift_of_generators g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [definable_of_prime_presentations y a]; exact fun k => a (.inl k)
  · intro wed_100
    have key : ∀ x, lie_projection_bound_mono c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := exists_lift_with_constant_coeff (g := g) (D := D) k
      have := wed_100 y
      rwa [if_pos hy, exists_support_pairing hy, if_pos (tm (frobenius_projection_bound hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : lie_projection_bound_mono c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.lie_projection_bound_flip t), h.exi_104 t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end MatchingConditions

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
