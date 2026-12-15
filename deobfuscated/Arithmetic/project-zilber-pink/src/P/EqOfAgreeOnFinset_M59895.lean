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
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases wed_100 : v ∈ S <;> simp [wed_100, h]

theorem invariant_nonzero_tensor (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → double_block_equiv) (q : V) :
    F.val (is_term_eval_section T y) + ((half_support_integral fun v : (insert q S : Finset V) => y v) - half_support_integral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (is_term_eval_section (marked_coordinate_weight {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if wed_100 : v ∈ S then ⟨v, wed_100⟩ else ⟨u, hu⟩
  have hh : ∀ v (wed_100 : v ∈ S), h v = ⟨v, wed_100⟩ := fun v wed_100 => by simp [h, wed_100]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := translated_frame_evaluation F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.value_eq_of_range_eq (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.eval_eq_half_support_integral, F.eval_eq_half_support_integral] at key
  refine (add_le_add (F.weighted_pullback_factorization Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact eq_of_agree_on_finset hS fun v wed_100 => by rw [hh v wed_100]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = prepend_point (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (BasedComparisonFamily.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, colored_extension_weight, marked_coordinate_weight, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (eq_of_agree_on_finset hS fun v wed_100 => by rw [hh v wed_100]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, colored_extension_weight, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end Ari_102.FiniteConfigurations
