module

public import P.LogBoundByMinorCard_M38355

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : FiniteFamilyData B}

def transformed_parameter_weight (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1 v)
  | .inr q, h, x => algebraic_independent_of_adjoin_eq_top (q.isLeft → x.2 = h.2.2 (faithful_killing_representation D q)) * algebraic_independent_of_adjoin_eq_top (hz q → x.1 = h.2.1 (faithful_killing_representation D q))

def nonempty_limit_model_reindex (T₀ : Inv_100 B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  power_series_lift_of_generators (fun h => T₀ h.2.1 h.2.2 h.1) (transformed_parameter_weight hz)

variable (T₀ : Inv_100 B Z₀ W₀ V X₀)

theorem siegel_node_weight_apply (x : ∀ p, transformed_pair_mem X₀ (fun _ : Q D => Z₀ × W₀) p) : nonempty_limit_model_reindex T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, algebraic_independent_of_adjoin_eq_top (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [nonempty_limit_model_reindex, power_series_lift_of_generators, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), transformed_parameter_weight, ← indicator_and_1, prod_indicator_eq_indicator_forall, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact indicator_congr ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_eq_zero_of_not wed_100.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem siegel_node_weight_eq_ite (x : ∀ p, transformed_pair_mem X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.siegel_node_weight D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, algebraic_independent_of_adjoin_eq_top (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [Inv_100.siegel_node_weight, algebraic_independent_of_adjoin_eq_top, ite_mul, one_mul, zero_mul]

def eventually_transfer_to_alg_closed_fields {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, transformed_pair_mem Y (fun _ => M) p') → transformed_pair_mem Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.kronecker_mul_vec_apply_1 D.kronecker_mul_vec_apply_1) q))

theorem based_comparison_push : BasedComparisonFamily (push (Sum.map id Sum.inl) (T₀.siegel_node_weight D.node)) (nonempty_limit_model_reindex (D := D) T₀ fun _ => True) := by
  refine BasedComparisonFamily.trans (T := nonempty_limit_model_reindex T₀ fun q => q.isLeft)
    (BasedComparisonFamily.sub' eventually_transfer_to_alg_closed_fields fun z => by rw [siegel_node_weight_apply, push, siegel_node_weight_eq_ite]; rfl) ?_
  refine based_comparison_reindex (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.loc_of_precomp id fun _ _ _ => rfl
  · exact Loc.loc_of_precomp id fun _ _ _ => by simp [transformed_parameter_weight]
  · exact Loc.pol_100 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [transformed_parameter_weight] using (sum_delta_mul (h.2.1 (faithful_killing_representation D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem siegel_node_weight_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.siegel_node_weight D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [siegel_node_weight_eq_ite, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (indicator_eq_zero_of_not fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (indicator_eq_zero_of_not fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X)

def exists_rational_matrix_polynomials : ∀ p, (∀ v, X v) × complex_function_condition_2 t → transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1 v)
  | .inr q, h, x => slice_intersection_dimension_bound t (finite_constraint_condition univ q) q (bound_index t q h.2) x.1 x.2

def arithmeticAction_1 : (∀ p, transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p) → ℚ := power_series_lift_of_generators (fun h => family_tensor t T h.2.1 h.1) (exists_rational_matrix_polynomials t)

def transform_pair_to_constant : ∀ p, transformed_pair_mem X t.summand_index_type p → transformed_pair_mem X (fun _ : Q D => NatBoundIndex t × LatticeSpanningWitness t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (LatticeSpanningWitness t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem partial_map_indicator_eq (a : D.A) (l l' : t.ArithmeticCompatibility) (m : t.auxiliary_matrix_minor) (o : LatticeSpanningWitness t) :
    slice_intersection_dimension_bound t (finite_constraint_condition univ (.inl a)) (.inl a) (l, m) (l', m) o = algebraic_independent_of_adjoin_eq_top (D.partial_map a = none → l' = l) := by
  cases h : D.partial_map a with
  | none => rw [slice_eq_indicator_of_not t (by simp [finite_constraint_condition, optional_coordinate_1, h])]; simp
  | some i => rw [slice_bound_eq_post t ⟨i, mem_univ i, h⟩]; simp [post]

theorem partial_assignment_value_single (x : ∀ p, transformed_pair_mem X t.summand_index_type p) : t.partial_assignment_value T x = arithmeticAction_1 t T fun p => transform_pair_to_constant t p (x p) := by
  rw [arithmeticAction_1, power_series_lift_of_generators, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, FiniteIndexData_1.partial_assignment_value]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, exists_rational_matrix_polynomials, transform_pair_to_constant, partial_map_indicator_eq, slice_bound_eq_post t (finite_constraint_iff_index_mem.2 (mem_univ _)),
        slice_eq_indicator_of_not t not_constraint_right, prod_indicator_eq_indicator_forall, post, bound_index, Function.update_self, prod_const_one, indicator_true, family_tensor]
      split_ifs with hx
      · rw [indicator_eq_one_of_true hx]
        ring
      · rw [indicator_eq_zero_of_not hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (slice_eq_indicator_of_not t not_constraint_right ..).trans (indicator_eq_zero_of_not fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_eq_zero_of_not wed_100.symm))

theorem based_comparison_partial_assignment : BasedComparisonFamily (t.partial_assignment_value T) (arithmeticAction_1 t T) := BasedComparisonFamily.sub' (transform_pair_to_constant t) (partial_assignment_value_single t T)

end Ari_102.FiniteConfigurations.FiniteSelections
