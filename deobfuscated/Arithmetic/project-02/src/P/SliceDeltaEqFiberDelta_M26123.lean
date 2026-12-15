import P.AevalPderivPolynomialAeval_M24923

noncomputable section

open Set

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Hyperbolic_1 (Space_1)

variable {B Y : Type}

theorem eval_fiber_discriminant (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) (x : B) (t : Space_1 1) :
    MvPolynomial.eval t (fiber_flags C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [fiber_flags, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem slice_delta_eq_fiber_delta (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (fiber_flags C T q x).Δ := by
  simp only [BoundaryClosedFlags.slice, fiber_flags]
  congr 2
  funext i
  fin_cases i <;> simp

theorem slice_point_eq_fiber_point (C : BoundaryClosedFlags B 1) (T : BoundaryClosedFlags Y 2) (q : Y → B) (x : B) (a : Space_1 2) :
    (T.slice a).p = (fiber_flags C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem boundary_flags_compatible.fiber_domain_subset_slice (h : boundary_flags_compatible C T q) (x : B) :
    (fiber_flags C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem boundary_flags_compatible.differentiable_germ_fiber_of_slice (h : boundary_flags_compatible C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).DifferentiablePointGerm f) :
    (fiber_flags C T q x).DifferentiablePointGerm f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.fiber_domain_subset_slice x (hσ.2.2 ξ hξ).1,
    by rw [slice_point_eq_fiber_point C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem boundary_flags_compatible.differentiable_germ_on_fiber (l : valued_field_extension_condition_3) (h : boundary_flags_compatible C T q) (hx : x ∈ C.Ω) (hf : T.DifferentiablePointGerm f) :
    (fiber_flags C T q x).DifferentiablePointGerm f :=
  h.differentiable_germ_fiber_of_slice (((l 1 Y T h.2.1).2 _ (by rw [slice_delta_eq_fiber_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem boundary_flags_compatible.differentiable_on_fiber (l : valued_field_extension_condition_3) (h : boundary_flags_compatible C T q) (hx : x ∈ C.Ω) (hf : T.is_differentiable_function f) :
    (fiber_flags C T q x).is_differentiable_function f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [slice_delta_eq_fiber_delta C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [slice_delta_eq_fiber_delta C T q x, slice_point_eq_fiber_point C T q x] at hc
  exact ⟨h.differentiable_germ_fiber_of_slice h1, a, c, fun y hy => hc y (h.fiber_domain_subset_slice x hy)⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
