module

public import P.FgAdjoinAndIsTranscendenceBasis_M89947

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
open Flat (half_support_integral)

theorem assignment_eq_indicator {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → double_block_equiv) (z : Fin 2 → M) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem coordinate_norm_sum_eq_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → double_block_equiv) (z) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).norm_sum_le_homogeneous_card z = 0 := by
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]

theorem pair_exponential_eq (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : double_block_equiv) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M ![p, q]).T (fun _ => m) = 1 := by simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, FiniteVariableFamily.support_integral_log_card, half_support_integral_pair]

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
  refine BasedComparisonFamily.based_comparison_of_weight_le (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem option_product_comparison : (weighted_product_bound_2 (Option J) X).BasedComparisonFamily (X ⊞ weighted_product_bound_2 J X) := by
  refine BasedComparisonFamily.based_comparison_of_weight_le (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem comparison_option_product : (X ⊞ weighted_product_bound_2 J X).BasedComparisonFamily (weighted_product_bound_2 (Option J) X) := by
  refine BasedComparisonFamily.based_comparison_of_weight_le (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem product_exponential_factor [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (weighted_product_bound_2 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover J ![(0 : double_block_equiv), !₂[0, h]]).mul (X.finite_variable_family_of_weighted_bounds h s)
  let r : (∀ v, ((weighted_product_bound_2 J X).finite_variable_family_of_weighted_bounds h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x MarkedLabel.o).1, (x MarkedLabel.z).1] i | .inr .o => (x MarkedLabel.o).2 | .inr .z => (x MarkedLabel.z).2
    | .inr .t => x MarkedLabel.t | .inr (.local_valuation_transfer_of_variable_family l) => x (MarkedLabel.local_valuation_transfer_of_variable_family l)
  have key := labelled_relation_of_reindex (a := (weighted_product_bound_2 J X).finite_variable_family_of_weighted_bounds h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, pair_exponential_eq, dist_zero_vertical hh]
    exact hb ▸ le_antisymm (key.1.ex_le_exp_mul F hG) (key.2.ex_le_exp_mul F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx MarkedLabel.o rfl); exact congrArg (·.1) (hx MarkedLabel.z rfl)]
    exacts [congrArg (·.2) (hx MarkedLabel.o rfl), congrArg (·.2) (hx MarkedLabel.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.local_valuation_transfer_of_variable_family _))]
  · intro x
    by_cases hx : (x MarkedLabel.o).1 = (x MarkedLabel.z).1 <;>
      simp [b, r, FiniteVariableFamily.mul, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .local_valuation_transfer_of_variable_family l => x' (.inr (.local_valuation_transfer_of_variable_family l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, b, FiniteVariableFamily.mul]; erw [Fintype.sum_sum_type]; simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, r, MarkedLabel.sum_eq]
end weighted_product_bound_2

theorem span_exponential_bound [Nonempty K] (P : WeightedIrreducibilityBounds H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.homogeneous_span_bound_of_nullstellensatz K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.finite_variable_family_of_weighted_bounds h h).mul (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.homogeneous_span_bound_of_nullstellensatz K).finite_variable_family_of_weighted_bounds h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x MarkedLabel.o | .inl .z => (x MarkedLabel.z).1.1 | .inl .t => (x MarkedLabel.z).1.2
    | .inl (.local_valuation_transfer_of_variable_family l) => x (MarkedLabel.local_valuation_transfer_of_variable_family l) | .inr i => ![(x MarkedLabel.z).2, x MarkedLabel.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, pair_exponential_eq, dist_vertical_eq_sub hs]
  refine hb ▸ (transfer_of_fiberwise_map (a := (P.homogeneous_span_bound_of_nullstellensatz K).finite_variable_family_of_weighted_bounds h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).ex_le_exp_mul F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx MarkedLabel.z rfl); exact hx MarkedLabel.t rfl]
    exacts [hx MarkedLabel.o rfl, congrArg (·.1.1) (hx MarkedLabel.z rfl), congrArg (·.1.2) (hx MarkedLabel.z rfl),
      hx _ rfl]
  · by_cases hx : (x MarkedLabel.z).2 = x MarkedLabel.t <;>
      simp [b, r, FiniteVariableFamily.mul, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, Fin.forall_fin_two, hx, eq_comm]
  · simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, b, FiniteVariableFamily.mul]; erw [Fintype.sum_sum_type]; simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, r, MarkedLabel.sum_eq]

open Classical in
@[reducible] def relation_height_data (H : FinitelyIndexedTypes) (K : Type) [Fintype K] : WeightedIrreducibilityBounds H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exponential_cardinality_lower_bound_1 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (relation_height_data H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover K ![(0 : double_block_equiv), !₂[0, s]]).T x =
      (relation_height_data H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [assignment_eq_indicator]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (transfer_of_fiberwise_map (a := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover K ![(0 : double_block_equiv), !₂[0, s]]) (b := (relation_height_data H K).finite_variable_family_of_weighted_bounds h s)
    (fun (x : Fin 2 → K) => MarkedLabel.assemble_indexed_family (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).ex_le_exp_mul F hG
  · rwa [pair_exponential_eq, dist_zero_vertical hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [coordinate_norm_sum_eq_zero]; exact (assembled_label_weight (K := K) (relation_height_data H K) h s _ _ _).ge

open Classical in
@[reducible] def field_range_le_of_ratios_generate (H : FinitelyIndexedTypes) (k₀ : K) (g : ℝ) : WeightedIrreducibilityBounds H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exists_cone_preimage (k₀ : K) (g : ℝ) (hG : 0 < G) : (field_range_le_of_ratios_generate H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (V := Empty) Unit Empty.elim).up g
  have h1 : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_eq_exp_of_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, FiniteVariableFamily.support_integral_log_card]
    simp
  have key : a.labelled_configuration_relation ((field_range_le_of_ratios_generate H k₀ g).finite_variable_family_of_weighted_bounds h s) ∧ ((field_range_le_of_ratios_generate H k₀ g).finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation a := by
    refine labelled_relation_of_reindex (fun _ => MarkedLabel.assemble_indexed_family () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, MarkedLabel.assemble_indexed_family])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := MarkedLabel.derivation_embedding_induction x
      have : k = k₀ ∧ y = H.blank := by by_contra eva_108; exact hx (by simp [MarkedLabel.assemble_indexed_family, eva_108])
      rw [this.1, this.2]
    · rw [assembled_label_weight]; simp [a, FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
  exact ha ▸ le_antisymm (key.2.ex_le_exp_mul F hG) (key.1.ex_le_exp_mul F hG)

theorem ex_le_of_subsingleton (P : WeightedIrreducibilityBounds H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (transfer_of_fiberwise_map (a := P.finite_variable_family_of_weighted_bounds h s) (b := P.finite_variable_family_of_weighted_bounds h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).ex_le_exp_mul F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
