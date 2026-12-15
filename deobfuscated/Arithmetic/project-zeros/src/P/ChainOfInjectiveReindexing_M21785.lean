module

public import P.Eval2PderivSumSmulMap_M69609
public import Q.EncardGeOfShortVector_M19235

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16

structure ProbabilityAction (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [fin_equiv_zmod : Fintype Z]
  [h_loc_17563 : Fintype W]
  [vertex_fintype : Fintype V]
  [vertex_decidable_eq : DecidableEq V]
  [sum_index_eq : ∀ v, Fintype (X v)]
  T : Inv_100 B Z W V X
  y : V → P

attribute [instance] ProbabilityAction.fin_equiv_zmod ProbabilityAction.h_loc_17563 ProbabilityAction.vertex_fintype ProbabilityAction.vertex_decidable_eq ProbabilityAction.sum_index_eq

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem annihilator_scalar_relation [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    labelled_configuration_relation (scalar_of_preserves_annihilator B c) y (scalar_of_preserves_annihilator B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (block_kernel_compatibility.exists_column_choice_for_det_product (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
  simp [scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, kernel_apply_1, h]

namespace ProbabilityAction

instance : Mul (ProbabilityAction P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, transformed_pair_mem S.X T.X, siegel_family_prod S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (ProbabilityAction P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, scalar_of_preserves_annihilator B 1, Empty.elim⟩⟩

abbrev chain_of_injective_reindexing (S : ProbabilityAction P B) (T : Inv_100 B S.Z S.W S.V S.X) : ProbabilityAction P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : ProbabilityAction P B) : Prop := labelled_configuration_relation S.T S.y T.T T.y

def size (S : ProbabilityAction P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : ProbabilityAction P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := labelled_configuration_relation.trans h h'
theorem Le.height_one_mul_of_valuation_le_one (h : S.Le T) (U : ProbabilityAction P B) : (U * S).Le (U * T) := labelled_configuration_relation.configuration_relation_product h
theorem action_mul_le_swap (S T : ProbabilityAction P B) : (S * T).Le (T * S) := labelled_configuration_relation.siegel_family_prod_comm
theorem Le.weighted_homogeneous_pair_rule (h : S.Le T) (U : ProbabilityAction P B) : (S * U).Le (T * U) := labelled_configuration_relation.configuration_relation_prod_right h

theorem mul_assoc_le (S T U : ProbabilityAction P B) : (S * T * U).Le (S * (T * U)) :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => flat_bound_of_surjective_tests (fun v => a (.inl (.inl v)))
      (flat_bound_of_surjective_tests (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem mul_right_assoc_le_left_assoc (S T U : ProbabilityAction P B) : (S * (T * U)).Le (S * T * U) :=
  (action_mul_le_swap S _).trans <| (mul_assoc_le T U S).trans <| (action_mul_le_swap T _).trans <|
    (mul_assoc_le U S T).trans (action_mul_le_swap U _)

theorem bijective_residue_action_criterion (S T U : ProbabilityAction P B) : (S * (T * U)).Le (T * (S * U)) :=
  (mul_right_assoc_le_left_assoc S T U).trans <| ((action_mul_le_swap S T).weighted_homogeneous_pair_rule U).trans (mul_assoc_le T S U)

theorem mul_one_le (S : ProbabilityAction P B) : (S * 1).Le S :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : ProbabilityAction P B) : S.Le (S * 1) :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm (·, ()) (g := fun a => flat_bound_of_surjective_tests a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem one_mul_action_le (S : ProbabilityAction P B) : (1 * S).Le S := (action_mul_le_swap 1 S).trans (mul_one_le S)
theorem mul_le_one_of_bounds (S : ProbabilityAction P B) : S.Le (1 * S) := (le_mul_one S).trans (action_mul_le_swap S 1)

theorem finite_place_matrix_entry_le_one_1 [Nonempty P] (S : ProbabilityAction P B) (i c) : (S.chain_of_injective_reindexing (eval2_pderiv_sum_smul_map i c)).Le 1 :=
  (coordinate_factor_relation i c S.y Empty.elim).trans (annihilator_scalar_relation c one_ne_zero _)

theorem one_le_log_norm_discr_sum [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 h
  exact (annihilator_scalar_relation 1 hx _).trans (transformed_configuration_relation _ _ _ z w x)

end ProbabilityAction

structure MonotoneSubadditiveFunctional (f : ProbabilityAction P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : ProbabilityAction P B) (T T' : Inv_100 B S.Z S.W S.V S.X),
    f (S.chain_of_injective_reindexing (T + T')) ≤ f (S.chain_of_injective_reindexing T) + f (S.chain_of_injective_reindexing T')

theorem MonotoneSubadditiveFunctional.congr {f : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional f) {S T : ProbabilityAction P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem MonotoneSubadditiveFunctional.one_add_sum_pos_and_ge [Nonempty P] {f : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional f) (S : ProbabilityAction P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.chain_of_injective_reindexing (∑ i ∈ s, eval2_pderiv_sum_smul_map i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.chain_of_injective_reindexing 0) 1 labelled_configuration_relation.exists_bounded_local_ideal_expansion
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (eval2_pderiv_sum_smul_map a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, eval2_pderiv_sum_smul_map i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (ProbabilityAction.finite_place_matrix_entry_le_one_1 S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← eq_sum_coordinate_factors S.T, card_univ] at this
  exact this

theorem subadditive_functional_cone [Nonempty P] :
    FiniteModularCombinatorics.Cone (fun S : ProbabilityAction P B => (S.size + 1 : ℝ)) {f | MonotoneSubadditiveFunctional f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonotoneSubadditiveFunctional g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonotoneSubadditiveFunctional g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonotoneSubadditiveFunctional g) => hg.add S T T') hf⟩
  add f (hf : MonotoneSubadditiveFunctional f) g (hg : MonotoneSubadditiveFunctional g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : MonotoneSubadditiveFunctional f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : MonotoneSubadditiveFunctional f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.height_one_mul_of_valuation_le_one S),
    fun U T T' => by
      have e : siegel_family_prod S.T (T + T') = siegel_family_prod S.T T + siegel_family_prod S.T T' := by
        funext z w x; simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, Pi.add_apply, mul_add]
      have := hf.add (S * U) (siegel_family_prod S.T T) (siegel_family_prod S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : MonotoneSubadditiveFunctional f) S T U := hf.congr (ProbabilityAction.bijective_residue_action_criterion S T U) (ProbabilityAction.bijective_residue_action_criterion T S U)
  one f (hf : MonotoneSubadditiveFunctional f) S := hf.congr (ProbabilityAction.mul_one_le S) (ProbabilityAction.le_mul_one S)
  norm_sq_mul_pow_le_sum_of_squares f (hf : MonotoneSubadditiveFunctional f) U := ⟨hf.nonneg U, hf.one_add_sum_pos_and_ge U⟩

theorem exists_log_configuration_functional [Nonempty P] {G : ℝ} (hG : 0 < G) {g : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : LabelledConfigurationFunctional P B G, ∀ S : ProbabilityAction P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have one_le_polynomial_size_1 : ∀ S : ProbabilityAction P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (ProbabilityAction.one_le_log_norm_discr_sum hS)
  obtain ⟨v, wed_100⟩ : ∃ v : ProbabilityAction P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : ProbabilityAction P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (wed_100 S).trans (if_neg hS)
  have prime_degree_bounds_map_cast_int_matrix : ∀ S T : ProbabilityAction P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (labelled_configuration_relation.local_factor_congruence hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (one_le_polynomial_size_1 S hS)) (h.mono _ _ hST)) hG.le
  have definable_eq : ∀ S T : ProbabilityAction P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (prime_degree_bounds_map_cast_int_matrix S T h2 (labelled_configuration_relation.local_factor_congruence h3 hT)) (prime_degree_bounds_map_cast_int_matrix T S h3 hT)
  have homogeneous_eval_ne_zero_and_place : ∀ S U R : ProbabilityAction P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (labelled_configuration_relation.local_factor_congruence h3 (siegel_family_prod_ne_zero hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (one_le_polynomial_size_1 S hS)).ne' (zero_lt_one.trans_le (one_le_polynomial_size_1 U hU)).ne',
      mul_add]
  have ex : ∀ S : ProbabilityAction P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (one_le_polynomial_size_1 S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (wed_100 _).trans (if_pos rfl)
            res := fun _ hST hS => prime_degree_bounds_map_cast_int_matrix _ _ (labelled_configuration_relation.labelled_relation_of_based_comparison hST) hS
            step := fun _ hST hS => prime_degree_bounds_map_cast_int_matrix _ _ (labelled_configuration_relation.relation_of_same_cycle hST) hS
            mul := fun y hS hT => homogeneous_eval_ne_zero_and_place _ _ _ (generator_product_relation _ _ y) (labelled_configuration_prod _ _ y) hS hT
            push := fun f T y hT => by apply definable_eq; exacts [push_configuration_relation f T y, support_transport_bound f T y, hT]
            number_field_polynomial_of_local_data := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : Inv_100.siegel_family_of_rat_function B T = 0
    · exact (wed_100 _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, Inv_100.siegel_family_of_rat_function B T, y⟩ 1 (labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (block_kernel_compatibility.exists_column_choice_for_det_product (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (one_le_polynomial_size_1 _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
