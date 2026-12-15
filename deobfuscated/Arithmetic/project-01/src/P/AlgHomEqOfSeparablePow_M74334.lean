import P.SharpConductorHypotheses_M17918
import P.SpecializeRenameEqAevalMap_M54911
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2 ProjectiveVarieties_1.E ProjectiveVarieties_1.E.projective_image_homogenization_principle
namespace projective_image_homogenization_principle
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem field_coordinate_relations_map (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    field_coordinate_relations k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ field_coordinate_relations k y τ π z Ξ t := by
  have a : ∀ h u, one_le_valuation_of_integral_ratios (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (one_le_valuation_of_integral_ratios τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨map_bilinear_expression φ τ π (t h), fun u => exists_uniform_adjoint_residual_bound φ (Ξ h u)⟩
  have b : ∀ s x : K, tuple_eval ![φ s] (φ x) = φ (tuple_eval ![s] x) := fun s x => (congrArg (tuple_eval · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (def_101 φ ![s] x)
  exact and_congr (local_orbit_comparison φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (local_orbit_comparison φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (tuple_eval ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem alg_hom_eq_of_separable_pow (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end projective_image_homogenization_principle
open projective_image_homogenization_principle

theorem finite_field_of_sharp_conductor : SharpConductorHypotheses → arithmetic_tuple_iff_exists_preimage := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', h_arg_3910, t', π', h1, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => exists_nonzero_specialization_denominator φ (abv_100 i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => exists_nonzero_specialization_denominator φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => exists_nonzero_specialization_denominator φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => exists_nonzero_specialization_denominator φ ((h_loc_9582 h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ h_loc_23822 using fun h u => exists_nonzero_specialization_denominator φ ((h_loc_9582 h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = h_arg_3910 := _root_.funext fun h => _root_.funext (h_loc_23822 h)
    choose v wed_100 using fun l i => exists_preimage_of_local_period_chart φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (wed_100 l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (homogeneous_relation_of_graded_vanishing φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (valuation_eval_degree_bound φ).1 (h5 I), fun i => ⟨n0.1 (abv_100 i).1, (valuation_eval_degree_bound φ).1 (abv_100 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (valuation_eval_degree_bound φ).1 (h7 l).2.1, (coordinate_derivative_of_simple_root φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (valuation_eval_degree_bound φ).1 ((h_loc_9582 h).1 u), fun a i => ⟨(valuation_eval_degree_bound φ).1 ((h_loc_9582 h).2 a i).1,
        (alg_hom_eq_of_separable_pow φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((h_loc_9582 h).2 a i).2⟩⟩, (field_coordinate_relations_map φ y τ π z Ξ t).1 h_loc_102⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (homogeneous_relation_of_graded_vanishing φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (valuation_eval_degree_bound φ).2 (h5 I), fun i => ⟨n0.2 (abv_100 i).1, (valuation_eval_degree_bound φ).2 (abv_100 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (valuation_eval_degree_bound φ).2 (h7 l).2.1, (coordinate_derivative_of_simple_root φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (valuation_eval_degree_bound φ).2 ((h_loc_9582 h).1 u), fun a i => ⟨(valuation_eval_degree_bound φ).2 ((h_loc_9582 h).2 a i).1,
        (alg_hom_eq_of_separable_pow φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((h_loc_9582 h).2 a i).2⟩⟩, (field_coordinate_relations_map φ y τ π z Ξ t).2 h_loc_102⟩

end ProjectiveVarieties_1.C
