import Mathlib
import P.ExistsSymplecticActionWithShift_M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private theorem aeval_subalgebra_apply {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def coordinate_function_subalgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : is_compatible_lie_extension) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ has_polynomial_relation_on D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, estimate_of_bounded_index, upper_half_plane_twist⟩ ⟨G, hG, aG, h_loc_16674⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G estimate_of_bounded_index aG).2,
      fun w => by simp [upper_half_plane_twist, h_loc_16674]⟩
  add_mem' := by
    rintro s t ⟨F, hF, estimate_of_bounded_index, upper_half_plane_twist⟩ ⟨G, hG, aG, h_loc_16674⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G estimate_of_bounded_index aG).1,
      fun w => by simp [upper_half_plane_twist, h_loc_16674]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem analytic_no_zero_divisors {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : is_compatible_lie_extension) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (coordinate_function_subalgebra D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra eva_108
  push Not at eva_108
  obtain ⟨hs, ht⟩ := eva_108
  obtain ⟨F, hF, -, upper_half_plane_twist⟩ := s.2
  obtain ⟨G, hG, -, h_loc_16674⟩ := t.2
  obtain ⟨wei_121, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [upper_half_plane_twist, h]))
  have h_loc_3456 : G =ᶠ[𝓝 (wei_121 : E)] 0 := by
    filter_upwards [(hF wei_121 wei_121.2).continuousAt.eventually_ne hw0, hD.mem_nhds wei_121.2] with w h1 h2
    have height_bound_prod := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, upper_half_plane_twist, h_loc_16674, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at height_bound_prod
    exact height_bound_prod.resolve_left h1
  have hne_106 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc wei_121.2 h_loc_3456
  exact ht (Subtype.ext (funext fun w => by simpa [h_loc_16674] using hne_106 w.2))

theorem analytic_eval_property : analytic_transition_condition_1 := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨wei_121, hw0, hR⟩ scaled_root_bound
  classical
  have hdom := analytic_no_zero_divisors a h0 hD hc
  let coords : d → coordinate_function_subalgebra D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let exists_finite_bihomogeneous_relations : κ → coordinate_function_subalgebra D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (coordinate_function_subalgebra D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → coordinate_function_subalgebra D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (coordinate_function_subalgebra D a h0).val.toRingHom
  have h_loc_7363 : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have h_loc_4054 : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_loc_7363, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_subalgebra_apply _ coords P w
  have h_mem_1227 : ∀ w, (point w).comp (MvPolynomial.aeval exists_finite_bihomogeneous_relations).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_loc_7363, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact aeval_subalgebra_apply _ exists_finite_bihomogeneous_relations P w
  have h_loc_302 : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : coordinate_function_subalgebra D a h0),
      (Polynomial.aeval x p).1 w = residue_weighted_subobject p (a w) (x.1 w) := by
    intro w p x
    rw [← h_loc_7363, Polynomial.aeval_def, Polynomial.hom_eval₂, h_loc_4054, residue_weighted_subobject, Polynomial.eval_map,
      h_loc_7363]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (coordinate_function_subalgebra D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, upper_half_plane_twist⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [h_loc_302, upper_half_plane_twist]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval exists_finite_bihomogeneous_relations).toRingHom with hf
  have h_loc_9543 : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, h_mem_1227]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h
    apply hR
    rw [← h_loc_9543 ⟨wei_121, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) eq_zero_of_rat_mul_integral
  refine ⟨g, hg0, fun w hw => ?_⟩
  have is_unit_of_matrix_base_change := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, h_loc_4054, Polynomial.map_mul, Polynomial.eval_mul, h_loc_9543] at is_unit_of_matrix_base_change
  rw [residue_weighted_subobject, is_unit_of_matrix_base_change]
  have := scaled_root_bound w hw
  rw [residue_weighted_subobject] at this
  rw [this, zero_mul]

end SiegelGeometry.holds_for_admissible_forms
