module

public import P.TensorFunctionalPush_M61536
public import P.HalfSupportIntegralEqRange_M85615
import P.SubLeSubOfStep_M14080
import P.ContinuousPrependEval_M54403

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
open ContinuousFiniteFamilies
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_agree_on_finset {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D wed_100 ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases wed_100 : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using wed_100), h v wed_100]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using wed_100)]

theorem invariant_nonzero_tensor (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → double_block_equiv) (q : V) :
    F.val (is_term_eval_section T y) + ((half_support_integral fun v : (insert q S : Finset V) => y v) - half_support_integral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (is_term_eval_section (marked_coordinate_weight {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if wed_100 : v ∈ S then ⟨v, wed_100⟩ else ⟨u, hu⟩
  have hh : ∀ v (wed_100 : v ∈ S), h v = ⟨v, wed_100⟩ := fun v wed_100 => dite_eq_left wed_100
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : TranslatedFrame G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := translated_frame_evaluation F (push_ne_zero h0 h) hG (fun v => y v) (y q)
  have before : F.val (is_term_eval_section T y) ≤ F.val (is_term_eval_section (push h T) fun v : S => y v) := by
    refine F.weighted_pullback_factorization (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine eq_of_agree_on_finset hS fun v wed_100 => ?_
    rw [hh v wed_100]
    exact (Function.update_self ..).symm
  have after : F.val (is_term_eval_section (colored_extension_weight (push h T) ⟨u, hu⟩ c') (prepend_point (y q) fun v : S => y v)) ≤
      F.val (is_term_eval_section (marked_coordinate_weight {u} q c T) y) := by
    have hy : (prepend_point (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, colored_extension_weight, marked_coordinate_weight, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (eq_of_agree_on_finset hS fun v wed_100 => by rw [hh v wed_100]) rfl
  have hg : F.g (prepend_point (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.value_eq_of_range_eq (by ext b; simp [Option.exists])
  rw [← F.eval_eq_half_support_integral, ← F.eval_eq_half_support_integral, ← hg]
  linarith

end Ari_102.FiniteConfigurations
