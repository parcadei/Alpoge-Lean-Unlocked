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

theorem colored_extension_evaluation : F.val (is_term_eval_section T y) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point (y u) y)) := by
  have hy : prepend_point (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.weighted_pullback_factorization (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [colored_extension_weight]) y

theorem rescaled_parameter_symmetry : F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points q p y)) ≤ F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : extend_by_two_points p q y = extend_by_two_points q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.weighted_pullback_factorization (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem colored_extension_eval_bound :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points (y u) p y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  have hy : extend_by_two_points (y u) p y = prepend_point p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ wed_100 => by simp [wed_100]) (by simp)]
  simp only [push, exists_rescaled_parameter_bounds, colored_extension_weight, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem colored_extension_eval_comparison :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points p p y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  have hy : extend_by_two_points p p y = prepend_point p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ wed_100 => by simp [wed_100]) (by simp)]
  simp only [push, exists_rescaled_parameter_bounds, colored_extension_weight, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end h_arg_13792

variable (F : Flat)

theorem convex_on_prepend_eval {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → double_block_equiv) : ConvexOn ℝ Set.univ fun q => F.val (is_term_eval_section S (prepend_point q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : prepend_point (a • q + b • q') y = a • prepend_point q y + b • prepend_point q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.convex_on_evaluation S).2 trivial trivial ha hb hab

theorem effective_bound_of_prime_power_window {y : V → double_block_equiv} {a b : double_block_equiv} (ha : a ∈ segment ℝ (y u) b) :
    F.val (is_term_eval_section (exists_rescaled_parameter_bounds T u c) (extend_by_two_points a b y)) ≤ F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) :=
  ((convex_on_prepend_eval F (exists_rescaled_parameter_bounds T u c) (prepend_point b y)).le_on_segment trivial trivial ha).trans
    (max_le (colored_extension_eval_bound T u c F.toMonotoneTensorFunctional y b) (colored_extension_eval_comparison T u c F.toMonotoneTensorFunctional y b))

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
