module

public import P.FgAdjoinAndIsTranscendenceBasis_M89947

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
open Flat (half_support_integral)

theorem assignment_eq_indicator {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → double_block_equiv) (z : Fin 2 → M) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem coordinate_norm_sum_eq_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → double_block_equiv) (z) : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).norm_sum_le_homogeneous_card z = 0 := by
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]

theorem product_family_value (a b : FiniteVariableFamily) (z) : (a.mul b).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card (fun v => z (.inl v)) + b.norm_sum_le_homogeneous_card fun v => z (.inr v) := by
  have : (a.mul b).norm_sum_le_homogeneous_card z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.wei_121 + b.wei_121) :=
    congrArg (· + (a.wei_121 + b.wei_121)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card]
  ring

theorem pair_exponential_eq (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : double_block_equiv) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M ![p, q]).T ≠ 0 := fun h => by
    have := (assignment_eq_indicator _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [FiniteVariableFamily.ex, ite_eq_right h0, FiniteVariableFamily.support_integral_log_card, half_support_integral_pair]

namespace WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def weighted_product_bound_2 (J : Type) [Fintype J] (X : WeightedIrreducibilityBounds H K) : WeightedIrreducibilityBounds H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section weighted_product_bound_2
variable {J J' : Type} [Fintype J] [Fintype J'] (X : WeightedIrreducibilityBounds H K)

omit [Fintype K] in
theorem product_comparison_of_injective (e : J → J') (he : Function.Injective e) : (weighted_product_bound_2 J X).BasedComparisonFamily (weighted_product_bound_2 J' X) := by
  classical
  exact .based_comparison_of_weight_le (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem option_product_comparison : (weighted_product_bound_2 (Option J) X).BasedComparisonFamily (X ⊞ weighted_product_bound_2 J X) := by
  classical
  refine .based_comparison_of_weight_le (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem comparison_option_product : (X ⊞ weighted_product_bound_2 J X).BasedComparisonFamily (weighted_product_bound_2 (Option J) X) := by
  classical
  refine .based_comparison_of_weight_le (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem product_exponential_factor [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (weighted_product_bound_2 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : FiniteVariableFamily := (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover J ![0, !₂[0, h]]).mul (X.finite_variable_family_of_weighted_bounds h s)
  let r : (∀ v, ((weighted_product_bound_2 J X).finite_variable_family_of_weighted_bounds h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (MarkedLabel.assemble_indexed_family (x .o).2 (x .z).2 (x .t) fun l => x (.local_valuation_transfer_of_variable_family l))
  have key : ((weighted_product_bound_2 J X).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation b ∧ b.labelled_configuration_relation ((weighted_product_bound_2 J X).finite_variable_family_of_weighted_bounds h s) := by
    refine labelled_relation_of_reindex r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.local_valuation_transfer_of_variable_family l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.local_valuation_transfer_of_variable_family l))]
    · refine Eq.trans ?_ (congrArg (· * _) (assignment_eq_indicator _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨MarkedLabel.assemble_indexed_family (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.local_valuation_transfer_of_variable_family l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
      rw [marked_label_weight, product_family_value]
      exact ((congrArg₂ (· + ·) (coordinate_norm_sum_eq_zero _ _) (marked_label_weight X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.ex_le_exp_mul F hG) (key.2.ex_le_exp_mul F hG)).trans ?_
  rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, pair_exponential_eq, dist_zero_vertical hh]
end weighted_product_bound_2

theorem span_exponential_bound [Nonempty K] (P : WeightedIrreducibilityBounds H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.homogeneous_span_bound_of_nullstellensatz K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : FiniteVariableFamily := (P.finite_variable_family_of_weighted_bounds h h).mul (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.homogeneous_span_bound_of_nullstellensatz K).finite_variable_family_of_weighted_bounds h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (MarkedLabel.assemble_indexed_family (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.local_valuation_transfer_of_variable_family l)) ![(x .z).2, x .t]
  have key : ((P.homogeneous_span_bound_of_nullstellensatz K).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation b := by
    refine transfer_of_fiberwise_map r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.local_valuation_transfer_of_variable_family l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (assignment_eq_indicator _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
      rw [marked_label_weight, product_family_value]
      exact ((congrArg₂ (· + ·) (marked_label_weight P h h a c.1.1 c.1.2 x) (coordinate_norm_sum_eq_zero _ _)).trans (add_zero _)).ge
  refine (key.ex_le_exp_mul F hG).trans_eq ?_
  rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, pair_exponential_eq, dist_vertical_eq_sub hs]

open Classical in
@[reducible] def relation_height_data (H : FinitelyIndexedTypes) (K : Type) [Fintype K] : WeightedIrreducibilityBounds H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exponential_cardinality_lower_bound_1 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (relation_height_data H K).ex F h s G := by
  classical
  have key : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover K ![0, !₂[0, s]]).labelled_configuration_relation ((relation_height_data H K).finite_variable_family_of_weighted_bounds h s) := by
    refine transfer_of_fiberwise_map (fun x : Fin 2 → K => MarkedLabel.assemble_indexed_family (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (assignment_eq_indicator _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (coordinate_norm_sum_eq_zero _ _).trans_le (assembled_label_weight (relation_height_data H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.ex_le_exp_mul F hG)
  rw [pair_exponential_eq, dist_zero_vertical hs]

open Classical in
@[reducible] def field_range_le_of_ratios_generate (H : FinitelyIndexedTypes) (k₀ : K) (g : ℝ) : WeightedIrreducibilityBounds H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exists_cone_preimage (k₀ : K) (g : ℝ) (hG : 0 < G) : (field_range_le_of_ratios_generate H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : FiniteVariableFamily := (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
  have hx : ((field_range_le_of_ratios_generate H k₀ g).finite_variable_family_of_weighted_bounds h s).T (MarkedLabel.assemble_indexed_family () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.labelled_configuration_relation ((field_range_le_of_ratios_generate H k₀ g).finite_variable_family_of_weighted_bounds h s) ∧ ((field_range_le_of_ratios_generate H k₀ g).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation b := by
    refine labelled_relation_of_reindex (fun _ => MarkedLabel.assemble_indexed_family () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [assembled_label_weight]
      simp [b, FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.ex_le_exp_mul F hG) (key.1.ex_le_exp_mul F hG)).trans ?_
  rw [FiniteVariableFamily.ex, ite_eq_right h0, FiniteVariableFamily.linear_forms_up, FiniteVariableFamily.support_integral_log_card]
  simp

theorem ex_le_of_subsingleton (P : WeightedIrreducibilityBounds H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (transfer_of_fiberwise_map (a := P.finite_variable_family_of_weighted_bounds h s) (b := P.finite_variable_family_of_weighted_bounds h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).ex_le_exp_mul F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.local_valuation_transfer_of_variable_family l) rfl]

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
