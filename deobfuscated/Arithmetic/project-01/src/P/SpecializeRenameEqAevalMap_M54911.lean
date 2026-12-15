import P.InseparableResidueComparison_M45289
import P.DefinableVectorCombination_M22110
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2
namespace projective_image_homogenization_principle
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem exists_uniform_adjoint_residual_bound (x : K) : ordered_iso_mul_inv (φ x) = φ (ordered_iso_mul_inv x) := by
  unfold ordered_iso_mul_inv
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem def_101 (t : Fin p → K) (x : K) : tuple_eval (fun a => φ (t a)) (φ x) = φ (tuple_eval t x) := by
  unfold tuple_eval
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem map_bilinear_expression (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    ordered_iso_mul_inv (u.1.elim 1 (φ ∘ τ) * sum_bilinear_columns_mul_transpose (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : sum_bilinear_columns_mul_transpose (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (sum_bilinear_columns_mul_transpose π (t ∘ u.2)) := by
    simp only [sum_bilinear_columns_mul_transpose, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, exists_uniform_adjoint_residual_bound]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        ordered_iso_mul_inv (u.1.elim 1 (φ ∘ τ) * sum_bilinear_columns_mul_transpose (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => tuple_eval (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => tuple_eval (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact map_bilinear_expression φ τ π t u
  · exact def_101 φ (t l) (z l)
  · exact (congrArg (tuple_eval fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (def_101 φ (t l) (z l)⁻¹)

theorem spe_100 (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end projective_image_homogenization_principle
open projective_image_homogenization_principle

theorem finite_coordinates_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_divisibility_condition := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, transcendence_basis_specialization_step, q, lq, c, lc, m, lm, f, coordinate_values, z', v', t', π', h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => exists_nonzero_specialization_denominator φ (abv_100 i).2
    obtain rfl : φ ∘ ξ = coordinate_values := _root_.funext hξ
    choose π hπ using fun I => exists_nonzero_specialization_denominator φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => exists_nonzero_specialization_denominator φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => exists_nonzero_specialization_denominator φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v wed_100 using fun l i => exists_preimage_of_local_period_chart φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (wed_100 l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, transcendence_basis_specialization_step, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (homogeneous_relation_of_graded_vanishing φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (valuation_eval_degree_bound φ).1 (h5 I), fun i => ⟨n0.1 (abv_100 i).1, (valuation_eval_degree_bound φ).1 (abv_100 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (valuation_eval_degree_bound φ).1 (h7 l).2.1, (coordinate_derivative_of_simple_root φ).1 (h7 l).2.2.1, fun h a => (valuation_eval_degree_bound φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (spe_100 φ (fun l => t h l a) (fun l => v l i) z _).1 (h_loc_9582 h a i),
      (local_orbit_comparison φ (fun _ => (map_zero φ).symm) (fun j => map_bilinear_expression φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 h_loc_102,
      (local_orbit_comparison φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 hlo_156⟩
  · rintro ⟨τ, rfl, k, transcendence_basis_specialization_step, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩
    exact ⟨k, transcendence_basis_specialization_step, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (homogeneous_relation_of_graded_vanishing φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (valuation_eval_degree_bound φ).2 (h5 I),
      fun i => ⟨n0.2 (abv_100 i).1, (valuation_eval_degree_bound φ).2 (abv_100 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (valuation_eval_degree_bound φ).2 (h7 l).2.1, (coordinate_derivative_of_simple_root φ).2 (h7 l).2.2.1, fun h a => (valuation_eval_degree_bound φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (spe_100 φ (fun l => t h l a) (fun l => v l i) z _).2 (h_loc_9582 h a i),
      (local_orbit_comparison φ (fun _ => (map_zero φ).symm) (fun j => map_bilinear_expression φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 h_loc_102,
      (local_orbit_comparison φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 hlo_156⟩

end ProjectiveVarieties_1.E
