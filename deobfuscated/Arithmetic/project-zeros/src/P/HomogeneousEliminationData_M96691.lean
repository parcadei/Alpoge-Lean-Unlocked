module

public import P.ExtendedBlockSupportBound_M24249

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem configuration_functional_of_reindexing (ψ : LabelledConfigurationFunctional P B G) {S : Inv_100 B Z' W' V X'} {T : Inv_100 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : Inv_100 B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, tensor_graph_transform (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : FiniteFamilyData B)

abbrev finite_index_type_2 : Type := {a : D.A // D.partial_map a = none} ⊕ D.J

def ind_103 : finite_index_type_2 D → B := Sum.elim (fun a => D.node a) D.indexed_value

abbrev HomogeneousEliminationData (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def to_homogeneous_elimination_data : finite_index_type_2 D → HomogeneousEliminationData D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (ArithmeticCompatibility auxiliary_matrix_minor : Type) (Dc : D.J → Type)

@[reducible] def elimination_data_family (X : V → Type) : HomogeneousEliminationData D V → Type :=
  transformed_pair_mem (transformed_pair_mem X (transformed_pair_mem (fun _ => ArithmeticCompatibility) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor))) fun j => ArithmeticCompatibility × Dc j × auxiliary_matrix_minor

def extend_by_product (T : Inv_100 B Z W V X) : Inv_100 B (Z × ArithmeticCompatibility) W (HomogeneousEliminationData D V) (elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.partial_map a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.indexed_value j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def level_seven_fiber_relations : D.J ⊕ D.J → Bool → HomogeneousEliminationData D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def homogeneous_elimination_generator : V ⊕ finite_index_type_2 D → HomogeneousEliminationData D V := Sum.elim (fun v => .inl (.inl v)) (to_homogeneous_elimination_data D)

variable [Fintype ArithmeticCompatibility] [Nonempty ArithmeticCompatibility] [Fintype auxiliary_matrix_minor] [Nonempty auxiliary_matrix_minor] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance inst_fintype_elimination_family (p : HomogeneousEliminationData D V) : Fintype (elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :=
  inferInstanceAs (Fintype (transformed_pair_mem (transformed_pair_mem X (transformed_pair_mem (fun _ => ArithmeticCompatibility) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor)))
    (fun j => ArithmeticCompatibility × Dc j × auxiliary_matrix_minor) p))

open Classical in
def extend_invariant_siegel_family (T : Inv_100 B Z W V X) : Inv_100 B ((Z × ArithmeticCompatibility) × Unit) (W × Unit) (HomogeneousEliminationData D V) fun _ =>
    (∀ p, transformed_pair_mem X (fun _ : finite_index_type_2 D => ArithmeticCompatibility) p) × ∀ e, transformed_pair_mem Dc (fun _ : D.J => auxiliary_matrix_minor) e :=
  ((T.extend_siegel_family (ind_103 D) fun _ => (univ : Finset ArithmeticCompatibility)).push (homogeneous_elimination_generator D)).exists_bounded_integer_kernel_generators
    (Inv_100.siegel_family_of_rat_function B (eval_section_eq_edge_sum (level_seven_fiber_relations D) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor)))

def square_corner_bounds_reindex : ∀ p : HomogeneousEliminationData D V, (∀ p, transformed_pair_mem X (fun _ : finite_index_type_2 D => ArithmeticCompatibility) p) ×
    (∀ e, transformed_pair_mem Dc (fun _ : D.J => auxiliary_matrix_minor) e) → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.partial_map a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary ArithmeticCompatibility
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem square_corner_bounds_reindex_2 (T : Inv_100 B Z W V X) (z w x) : extend_invariant_siegel_family D ArithmeticCompatibility auxiliary_matrix_minor Dc T z w x =
    extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => square_corner_bounds_reindex D ArithmeticCompatibility auxiliary_matrix_minor Dc p (x p) := by
  classical
  simp only [extend_invariant_siegel_family, extend_by_product, Inv_100.exists_bounded_integer_kernel_generators, Inv_100.push, Inv_100.extend_siegel_family, Inv_100.siegel_family_of_rat_function, Ari_102.exists_bounded_integer_kernel_generators, Ari_102.push, eval_section_eq_edge_sum,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [square_corner_bounds_reindex, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [square_corner_bounds_reindex, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem extend_family_ne_zero {A : Type} {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.extend_siegel_family node (fun _ => (univ : Finset ArithmeticCompatibility)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary ArithmeticCompatibility
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => transformed_pair_mem X (fun _ => ArithmeticCompatibility) p) x fun _ => m, ?_⟩⟩⟩
  simp only [Inv_100.extend_siegel_family]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem push_ne_zero_2 {V' : Type} [Fintype V'] [DecidableEq V'] {T : Inv_100 B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, Ari_102.push_ne_zero hw f⟩⟩

theorem transformed_pair_nonempty : ∀ e, Nonempty (transformed_pair_mem Dc (fun _ : D.J => auxiliary_matrix_minor) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty auxiliary_matrix_minor)

open Classical in
theorem fiber_relations_edge_sum : eval_section_eq_edge_sum (level_seven_fiber_relations D (V := V)) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (transformed_pair_nonempty D auxiliary_matrix_minor Dc e).some, by simp [eval_section_eq_edge_sum]⟩

theorem transformed_tensor_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) : extend_invariant_siegel_family D ArithmeticCompatibility auxiliary_matrix_minor Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (push_ne_zero_2 (extend_family_ne_zero ArithmeticCompatibility h0 (ind_103 D)) (homogeneous_elimination_generator D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), Ari_102.siegel_product_ne_zero hw (fiber_relations_edge_sum D auxiliary_matrix_minor Dc)⟩⟩

theorem extend_by_product_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) : extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T ≠ 0 := fun h =>
  transformed_tensor_ne_zero D ArithmeticCompatibility auxiliary_matrix_minor Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (square_corner_bounds_reindex_2 D ArithmeticCompatibility auxiliary_matrix_minor Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem edge_compatible_siegel_bound (hG : 0 < G) (ψ : LabelledConfigurationFunctional P B G) {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id)
    {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (π : HomogeneousEliminationData D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // ind_103 D h = b} => π (to_homogeneous_elimination_data D h)) * Real.log (Fintype.card ArithmeticCompatibility) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card auxiliary_matrix_minor)) ≤
      ψ.val (extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T) π := by
  classical
  haveI := transformed_pair_nonempty D auxiliary_matrix_minor Dc
  have hL := extend_family_ne_zero ArithmeticCompatibility h0 (ind_103 D)
  have hW : Inv_100.siegel_family_of_rat_function B (eval_section_eq_edge_sum (level_seven_fiber_relations D (V := V)) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor)) ≠ 0 := fun h =>
    fiber_relations_edge_sum D auxiliary_matrix_minor Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ homogeneous_elimination_generator D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (to_homogeneous_elimination_data D h) :=
    funext fun p => by cases p <;> rfl
  have finite_prime_condition_of_max_valuation_diff := hF (eval_section_eq_edge_sum (level_seven_fiber_relations D (V := V)) (transformed_pair_mem Dc fun _ => auxiliary_matrix_minor)) π
  rw [Function.id_comp] at finite_prime_condition_of_max_valuation_diff
  refine le_trans (le_of_eq ?_) (configuration_functional_of_reindexing ψ (Equiv.prodUnique (Z × ArithmeticCompatibility) Unit) Prod.fst
    (square_corner_bounds_reindex D ArithmeticCompatibility auxiliary_matrix_minor Dc) (square_corner_bounds_reindex_2 D ArithmeticCompatibility auxiliary_matrix_minor Dc T) (transformed_tensor_ne_zero D ArithmeticCompatibility auxiliary_matrix_minor Dc h0) π)
  rw [extend_invariant_siegel_family, ψ.mul π (push_ne_zero_2 hL _) hW, ψ.push _ π hL, hπ,
    ψ.eval_extended_family_eq_sum hG h0 _ _ _ (fun _ => (univ : Finset ArithmeticCompatibility)) fun _ => univ_nonempty,
    finite_prime_condition_of_max_valuation_diff, F.eval_section_eq_edge_sum, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end Ari_102.FiniteConfigurations.FiniteProduct_1
