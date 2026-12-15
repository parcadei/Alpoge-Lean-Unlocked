import P.ExistsUniversalChartOverlap_M42243

namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open MvPolynomial

namespace number_field_polynomial_evaluation_1

theorem local_coordinate_height_succ (e : ℕ → ℕ) (U j : ℕ) : local_coordinate_height e U (j + 1) = scaled_span_pow_mul_mem e (local_coordinate_height e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem local_coordinate_height_le_succ (e : ℕ → ℕ) (U j : ℕ) : local_coordinate_height e U j ≤ local_coordinate_height e U (j + 1) := by
  rw [local_coordinate_height_succ]
  exact Nat.le_add_right _ _

theorem le_local_coordinate_height (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ local_coordinate_height e U j
  | 0 => le_rfl
  | j + 1 => (le_local_coordinate_height e U j).trans (local_coordinate_height_le_succ e U j)

theorem projective_point_field_condition_mono_1 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : NumberFieldPolynomials_2.projective_point_field_condition β n G) : NumberFieldPolynomials_2.projective_point_field_condition β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end number_field_polynomial_evaluation_1

open number_field_polynomial_evaluation_1 in
theorem number_field_evaluation_criterion : number_field_polynomial_evaluation_1 := by
  intro hAdd h_arg_3723 τ F _ _ _ _ β x e U j S v ι ρ wed_100 hcard hmax h_loc_18716 house_zero_2
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra eva_108
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s wed_100 (local_coordinate_height_le_succ e U j)
      (projective_point_field_condition_mono_1 (le_local_coordinate_height e U (j + 1)) (h_loc_18716 i)) (house_zero_2 i) hs eva_108 (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, h_loc_22190, h_loc_17913⟩
    obtain ⟨s, hs, S', hS'⟩ := h_arg_3723 τ F β x _ _ S v H wed_100 hH hHs h_loc_22190 h_loc_17913
    rw [local_coordinate_height_succ] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
