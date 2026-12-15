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

theorem siegel_family_prod_add {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : Inv_100 B Z' W' V' X')
    (S T : Inv_100 B Z W V X) : siegel_family_prod U (S + T) = siegel_family_prod U S + siegel_family_prod U T := by
  funext z w x; simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, Pi.add_apply, mul_add]

theorem annihilator_scalar_relation [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : labelled_configuration_relation (scalar_of_preserves_annihilator B c) y (scalar_of_preserves_annihilator B c') y :=
  labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (block_kernel_compatibility.exists_column_choice_for_det_product (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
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
    (g := fun a => flat_bound_of_surjective_tests (fun v => a (.inl (.inl v))) (flat_bound_of_surjective_tests (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem mul_right_assoc_le_left_assoc (S T U : ProbabilityAction P B) : (S * (T * U)).Le (S * T * U) :=
  (action_mul_le_swap ..).trans <| ((action_mul_le_swap T U).weighted_homogeneous_pair_rule S).trans <| (mul_assoc_le U T S).trans <|
    (action_mul_le_swap ..).trans ((action_mul_le_swap T S).weighted_homogeneous_pair_rule U)

theorem bijective_residue_action_criterion (S T U : ProbabilityAction P B) : (S * (T * U)).Le (T * (S * U)) :=
  (mul_right_assoc_le_left_assoc ..).trans (((action_mul_le_swap S T).weighted_homogeneous_pair_rule U).trans (mul_assoc_le ..))

theorem mul_one_le (S : ProbabilityAction P B) : (S * 1).Le S :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : ProbabilityAction P B) : S.Le (S * 1) :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => flat_bound_of_surjective_tests a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem one_mul_action_le (S : ProbabilityAction P B) : (1 * S).Le S := (action_mul_le_swap ..).trans (mul_one_le S)
theorem mul_le_one_of_bounds (S : ProbabilityAction P B) : S.Le (1 * S) := (le_mul_one S).trans (action_mul_le_swap ..)

theorem finite_place_matrix_entry_le_one_1 [Nonempty P] (S : ProbabilityAction P B) (i c) : (S.chain_of_injective_reindexing (eval2_pderiv_sum_smul_map i c)).Le 1 :=
  (coordinate_factor_relation i c S.y Empty.elim).trans (annihilator_scalar_relation c one_ne_zero _)

theorem one_le_log_norm_discr_sum [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := family_ne_zero_iff.1 h
  (annihilator_scalar_relation 1 h _).trans (transformed_configuration_relation S.T S.y Empty.elim z w x)

end ProbabilityAction

structure MonotoneSubadditiveFunctional (f : ProbabilityAction P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : ProbabilityAction P B) (T T' : Inv_100 B S.Z S.W S.V S.X), f (S.chain_of_injective_reindexing (T + T')) ≤ f (S.chain_of_injective_reindexing T) + f (S.chain_of_injective_reindexing T')

theorem MonotoneSubadditiveFunctional.congr {f : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional f) {S T : ProbabilityAction P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem MonotoneSubadditiveFunctional.one_add_sum_pos_and_ge [Nonempty P] {f : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional f) (S : ProbabilityAction P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.chain_of_injective_reindexing (∑ i ∈ t, eval2_pderiv_sum_smul_map i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.chain_of_injective_reindexing 0) 1 labelled_configuration_relation.exists_bounded_local_ideal_expansion
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.finite_place_matrix_entry_le_one_1 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← eq_sum_coordinate_factors] at this

theorem subadditive_functional_cone [Nonempty P] : FiniteModularCombinatorics.Cone (fun S : ProbabilityAction P B => (S.size + 1 : ℝ)) {f | MonotoneSubadditiveFunctional f} where
  closed := by
    have : {f : ProbabilityAction P B → ℝ | MonotoneSubadditiveFunctional f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : ProbabilityAction.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : ProbabilityAction P B, ⋂ T, ⋂ T', {f | f (S.chain_of_injective_reindexing (T + T')) ≤ f (S.chain_of_injective_reindexing T) + f (S.chain_of_injective_reindexing T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.height_one_mul_of_valuation_le_one U), fun S T T' => by
    have := hf.3 (U * S) (siegel_family_prod U.T T) (siegel_family_prod U.T T')
    rwa [← siegel_family_prod_add] at this⟩
  comm f hf S T U := MonotoneSubadditiveFunctional.congr hf (ProbabilityAction.bijective_residue_action_criterion ..) (ProbabilityAction.bijective_residue_action_criterion ..)
  one f hf S := MonotoneSubadditiveFunctional.congr hf S.mul_one_le S.le_mul_one
  norm_sq_mul_pow_le_sum_of_squares f hf U := ⟨hf.1 U, MonotoneSubadditiveFunctional.one_add_sum_pos_and_ge hf U⟩

theorem exists_log_configuration_functional [Nonempty P] {G : ℝ} (hG : 0 < G) {g : ProbabilityAction P B → ℝ} (h : MonotoneSubadditiveFunctional g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : LabelledConfigurationFunctional P B G, ∀ S : ProbabilityAction P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : ProbabilityAction P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (ProbabilityAction.one_le_log_norm_discr_sum hS))
  have prime_degree_bounds_map_cast_int_matrix : ∀ S T : ProbabilityAction P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (labelled_configuration_relation.local_factor_congruence H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => prime_degree_bounds_map_cast_int_matrix ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (labelled_configuration_relation.labelled_relation_of_based_comparison H) hS,
    fun y H hS => prime_degree_bounds_map_cast_int_matrix ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (labelled_configuration_relation.relation_of_same_cycle H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (siegel_product_ne_zero hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (generator_product_relation S T y) (labelled_configuration_prod S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (prime_degree_bounds_map_cast_int_matrix ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (push_configuration_relation f T y) ((support_transport_bound f T y).local_factor_congruence hT))
      (prime_degree_bounds_map_cast_int_matrix ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (support_transport_bound f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : ProbabilityAction.Le ⟨_, _, _, _, Inv_100.siegel_family_of_rat_function B T, y⟩ 1 :=
      labelled_configuration_relation.labelled_relation_of_coordinates (T := scalar_of_preserves_annihilator B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (block_kernel_compatibility.exists_column_choice_for_det_product (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function, kernel_apply_1]
    rw [h.congr this (ProbabilityAction.one_le_log_norm_discr_sum hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : Inv_100 B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
