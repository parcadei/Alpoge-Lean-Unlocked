import P.ExplicitBounds_M91209
import P.Count_M75697

open w_arith.Hyperbolic_1 in
theorem SmoothHypersurfaces_1.filtered_model_lift_of_adapted_family : differential_measure_condition_8 → bombieri_lang_conjecture_5 → SmoothHypersurfaces_1.is_adapted_family → SmoothHypersurfaces_1.rooted_direction_relation := by
  intro ms sc bounded_relation_complexity_of_section_coordinate k E _ _ _ _ p Y ξ t Δ Z X w B p0 b c x0 x exists_uniform_valuation_bound_of_is_algebraic l
  have : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
  obtain ⟨a, h⟩ := (sc k E _ Y ξ p0 b).2
  obtain ⟨τ, u, e, v⟩ := ms _ _ 1 1 Z (fun b => complexify_polynomial (X b)) w 1 B p0 zero_le_one (by rw [pow_one, c.1]; exact (congrArg complexify_polynomial x0).trans (Polynomial.map_C _)) exists_uniform_valuation_bound_of_is_algebraic
    (fun q m => by rw [Nat.cast_one, one_mul, one_mul]; exact l q m) (2 * 3 ^ p * a + 1 : ℕ)
  obtain ⟨m, ⟨r, S, n, i, d⟩, j, y, f, g, z⟩ := (v.and (SmoothHypersurfaces_1.matrix_of_continuous_polynomial.count_1 a p e u)).exists
  rw [f, g] at d
  obtain ⟨s, q, o⟩ := bounded_relation_complexity_of_section_coordinate k E _ _ _ _ r Y.x ξ t Δ Z X S c x i d
  exact ⟨j, by_contra fun w => (z r (h (j + 1) j y r s (fun t m => by_contra fun n => w ⟨t, n, m⟩) q o)).not_ge n⟩
