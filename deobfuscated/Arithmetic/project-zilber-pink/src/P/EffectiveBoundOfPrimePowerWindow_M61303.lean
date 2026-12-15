module

public import P.ExistsRescaledParameterBounds_M33708

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section h_arg_13792
variable (F : MonotoneTensorFunctional P) (y : V → P) (q p : P)

theorem colored_extension_evaluation :
    F.val (is_term_eval_section T y) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point (y u) y)) := by
  have e : prepend_point (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.weighted_pullback_factorization _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [colored_extension_weight]) y

theorem rescaled_parameter_symmetry :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points q p y)) ≤ F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points p q y)) := by
  have e :
      extend_by_two_points p q y = extend_by_two_points q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.weighted_pullback_factorization _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [exists_rescaled_parameter_bounds, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem colored_extension_eval_bound :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points (y u) p y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  have e : extend_by_two_points (y u) p y = prepend_point p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.weighted_pullback_factorization id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, exists_rescaled_parameter_bounds, colored_extension_weight, id]
  split_ifs <;> simp_all

theorem colored_extension_eval_comparison :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points p p y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  have e : extend_by_two_points p p y = prepend_point p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.weighted_pullback_factorization id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, exists_rescaled_parameter_bounds, colored_extension_weight, id]
  split_ifs <;> simp_all
end h_arg_13792

variable (F : Flat)

theorem convex_on_prepend_eval {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → double_block_equiv) :
    ConvexOn ℝ Set.univ fun q => F.val (is_term_eval_section S (prepend_point q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : prepend_point (s • a + t • b) y = s • prepend_point a y + t • prepend_point b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.convex_on_evaluation S).2 trivial trivial hs ht hst

theorem effective_bound_of_prime_power_window {y : V → double_block_equiv} {a b : double_block_equiv} (ha : a ∈ segment ℝ (y u) b) :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points a b y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) :=
  ((convex_on_prepend_eval F (exists_rescaled_parameter_bounds T u c) (prepend_point b y)).le_on_segment trivial trivial ha).trans
    (max_le (colored_extension_eval_bound T u c F.toMonotoneTensorFunctional y b) (colored_extension_eval_comparison T u c F.toMonotoneTensorFunctional y b))

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
