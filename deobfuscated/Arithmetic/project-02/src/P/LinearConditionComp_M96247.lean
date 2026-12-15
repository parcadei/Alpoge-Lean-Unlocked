import P.WittVectorRing_M16209

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped Classical

namespace FieldUnitGroup

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem linear_map_condition_comp (hf : witt_vector_matrix_independence_condition_1) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : linear_map_condition E) : linear_map_condition (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem linear_condition_comp (hf : witt_vector_matrix_independence_condition_1) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : linear_map_condition E') : linear_map_condition (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem linear_map_condition_add (hf : witt_vector_matrix_independence_condition_1) {E E' : X →ₗ[k] Y} (h : linear_map_condition E) (h' : linear_map_condition E') : linear_map_condition (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem exists_finite_vanishing_test (hf : witt_vector_matrix_independence_condition_1) {E E' : X →ₗ[k] Y} (h : linear_map_condition E) (h' : linear_map_condition E') : linear_map_condition (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem endomorphism_trace_add (hf : witt_vector_matrix_independence_condition_1) {E E' : End k X} (h : linear_map_condition E) (h' : linear_map_condition E') :
    endomorphism_trace (E + E') = endomorphism_trace E + endomorphism_trace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem endomorphism_trace_sub (hf : witt_vector_matrix_independence_condition_1) {E E' : End k X} (h : linear_map_condition E) (h' : linear_map_condition E') :
    endomorphism_trace (E - E') = endomorphism_trace E - endomorphism_trace E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem trace_comp_comm_1 (hf : witt_vector_matrix_independence_condition_1) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : linear_map_condition u) :
    endomorphism_trace (u ∘ₗ v) = endomorphism_trace (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end FieldUnitGroup

open FieldUnitGroup in
theorem matrix_independence_of_group_action : endomorphism_pairing_of_trace_laws := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, lie_bracket_eq_zero_of_ne⟩ := hps
  have noetherian_height_reduction : ∀ (T : End k A) (U : End k V), linear_map_condition (p ∘ₗ T - U ∘ₗ p) → linear_map_condition (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact exists_finite_vanishing_test hf (linear_condition_comp hf s h) (linear_map_condition_comp hf U lie_bracket_eq_zero_of_ne)
  have key : ∀ (T T' : End k A) (U U' : End k V), linear_map_condition (p ∘ₗ T - U ∘ₗ p) → linear_map_condition (p ∘ₗ T' - U' ∘ₗ p) →
      linear_map_condition (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      endomorphism_pairing p s (T * T') (U * U') = endomorphism_trace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        endomorphism_trace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        endomorphism_trace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        endomorphism_trace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + endomorphism_trace ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        endomorphism_trace (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := noetherian_height_reduction T U h
    have hle_121 := noetherian_height_reduction T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := linear_condition_comp hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := linear_condition_comp hf U' hE
    have h3 := linear_map_condition_comp hf U hle_121
    have h4 := linear_condition_comp hf (T' ∘ₗ s) he
    have h5 := linear_map_condition_comp hf (p ∘ₗ T) h4
    refine ⟨eq ▸ linear_map_condition_add hf (linear_map_condition_add hf (linear_map_condition_add hf h1 h2) h3) h5, ?_⟩
    have ope_100 : endomorphism_trace ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        endomorphism_trace ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        endomorphism_trace (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← trace_comp_comm_1 hf _ _ h4]
      have scaled_matrix_intertwining : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [scaled_matrix_intertwining, endomorphism_trace_sub hf (linear_condition_comp hf (T' ∘ₗ T) he)
        (linear_map_condition_comp hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (linear_condition_comp hf T he))]
    show endomorphism_trace ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + endomorphism_trace (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, endomorphism_trace_add hf (linear_map_condition_add hf (linear_map_condition_add hf h1 h2) h3) h5, endomorphism_trace_add hf (linear_map_condition_add hf h1 h2) h3,
      endomorphism_trace_add hf h1 h2, ope_100]
    ring
  obtain ⟨shifted_commutator_sandwich_eq_zero, r1⟩ := key T T' U U' hT hT'
  obtain ⟨mul_106, r2⟩ := key T' T U' U hT' hT
  have hE := noetherian_height_reduction T U hT
  have hle_121 := noetherian_height_reduction T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : endomorphism_pairing p s (T * T' - T' * T) (U * U' - U' * U) =
        endomorphism_pairing p s (T * T') (U * U') - endomorphism_pairing p s (T' * T) (U' * U) := by
      unfold endomorphism_pairing
      have bracket_quadratic_form_le : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have definable_formula_exists_arrays : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [bracket_quadratic_form_le, definable_formula_exists_arrays, endomorphism_trace_sub hf (linear_condition_comp hf _ he) (linear_condition_comp hf _ he), endomorphism_trace_sub hf shifted_commutator_sandwich_eq_zero mul_106]
      ring
    have s1 := trace_comp_comm_1 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (linear_condition_comp hf T he)
    have s2 := trace_comp_comm_1 hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) hle_121
    have mul_vec_eq_zero_of_det_ne_zero := trace_comp_comm_1 hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have determinant_product_equations_of_pos := trace_comp_comm_1 hf (p ∘ₗ T' ∘ₗ s - U') U hle_121
    rw [lsub, r1, r2, s1, s2, ← mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact exists_finite_vanishing_test hf (linear_map_condition_add hf (linear_condition_comp hf T' hT) (linear_map_condition_comp hf U hT'))
      (linear_map_condition_add hf (linear_condition_comp hf T hT') (linear_map_condition_comp hf U' hT))
  · unfold endomorphism_pairing
    have bracket_quadratic_form_le : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have definable_formula_exists_arrays : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays, endomorphism_trace_add hf (linear_condition_comp hf _ he) (linear_condition_comp hf _ he), endomorphism_trace_add hf hE hle_121]
    ring
  · intro h_arg_1029 h
    unfold endomorphism_pairing
    have q : p ∘ₗ T ∘ₗ s - h_arg_1029 = (p ∘ₗ T ∘ₗ s - U) + (U - h_arg_1029) := by abel
    rw [q, endomorphism_trace_add hf hE h]
    ring

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
