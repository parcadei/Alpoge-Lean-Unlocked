module
public import P.PermutedDensityOperator_M02563

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

section
variable {L : Type} [Field L]

theorem max_neg_sub_max (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem log_proximity_add_log_le (norm_bound_operator_action : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ norm_bound_operator_action (1 - y)) :
    local_value (fun z => -Real.log (norm_bound_operator_action z)) y + Real.log (norm_bound_operator_action y) ≤ Real.log 2 := by
  have hb : 0 < norm_bound_operator_action (1 - y) := norm_bound_operator_action.pos (sub_ne_zero.mpr (Ne.symm h1))
  have exh_100 : -Real.log 2 ≤ Real.log (norm_bound_operator_action (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := max_neg_sub_max (Real.log (norm_bound_operator_action y))
  show max (-Real.log (norm_bound_operator_action y)) 0 + max (-Real.log (norm_bound_operator_action (1 - y))) 0 - max (- -Real.log (norm_bound_operator_action y)) 0 +
    Real.log (norm_bound_operator_action y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (norm_bound_operator_action (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem log_proximity_add_log_sub_le (norm_bound_operator_action : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : norm_bound_operator_action (1 - y) < 1 / 2) :
    local_value (fun z => -Real.log (norm_bound_operator_action z)) y + Real.log (norm_bound_operator_action (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < norm_bound_operator_action (1 - y) := norm_bound_operator_action.pos (sub_ne_zero.mpr (Ne.symm h1))
  have h_loc_16003 : (1 : ℝ) ≤ norm_bound_operator_action y + norm_bound_operator_action (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := norm_bound_operator_action.add_le y (1 - y)
    rwa [e, norm_bound_operator_action.map_one] at this
  have hlb : Real.log (norm_bound_operator_action (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (norm_bound_operator_action y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := max_neg_sub_max (Real.log (norm_bound_operator_action y))
  show max (-Real.log (norm_bound_operator_action y)) 0 + max (-Real.log (norm_bound_operator_action (1 - y))) 0 - max (- -Real.log (norm_bound_operator_action y)) 0 +
    Real.log (norm_bound_operator_action (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (norm_bound_operator_action (1 - y)))]
  linarith

theorem scaled_log_proximity_bound (norm_bound_operator_action : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, coordinate_transform_triple u y ≠ 0 ∧ triple_transform u y ≠ 0 ∧
      local_value (fun z => -Real.log (norm_bound_operator_action z)) y - (Real.log 2 - Real.log (norm_bound_operator_action N)) ≤
        Real.log (norm_bound_operator_action (N * triple_transform u y / coordinate_transform_triple u y)) := by
  have ha : 0 < norm_bound_operator_action y := norm_bound_operator_action.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < norm_bound_operator_action N := norm_bound_operator_action.pos hN
  have c0 : coordinate_transform_triple (0 : Fin 3) y = y := rfl
  have d0 : triple_transform (0 : Fin 3) y = 1 := rfl
  have c1 : coordinate_transform_triple (1 : Fin 3) y = 1 - y := rfl
  have d1 : triple_transform (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ norm_bound_operator_action (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := log_proximity_add_log_le norm_bound_operator_action h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (norm_bound_operator_action.pos hb').ne']
    have := log_proximity_add_log_sub_le norm_bound_operator_action h1 h
    linarith

def coordinate_density_operator {d : ℕ} (u : Fin 3) (i : Fin d) : TensorDensityOperator d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem chart_coordinate_eq_factorial_mul {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (coordinate_density_operator u i).exists_valuation_adapted_coordinates ζ x = (d.factorial : L) * coordinate_transform_triple u (x i) := by
  simp [coordinate_density_operator, TensorDensityOperator.exists_valuation_adapted_coordinates]

theorem chart_prime_factors_eq_smul {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (coordinate_density_operator u i).prime_factors_at_chart ζ x g = ((d.factorial : L) * triple_transform u (x i)) • g i := by
  ext k
  simp [coordinate_density_operator, TensorDensityOperator.prime_factors_at_chart, Finset.sum_apply, mul_assoc]

theorem normalized_chart_prime_factors {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : coordinate_transform_triple u (x i) ≠ 0) :
    ((d.factorial : L) / (coordinate_density_operator u i).exists_valuation_adapted_coordinates ζ x) • (coordinate_density_operator u i).prime_factors_at_chart ζ x g =
      ((d.factorial : L) * triple_transform u (x i) / coordinate_transform_triple u (x i)) • g i := by
  rw [chart_coordinate_eq_factorial_mul, chart_prime_factors_eq_smul, smul_smul]
  congr 1
  field_simp

end

theorem absolute_value_matrix_condition : integral_ideal_bound := by
  intro L _ _ d s ζ x g A norm_bound_operator_action hx dif_105
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => scaled_log_proximity_bound norm_bound_operator_action hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * triple_transform (u a) (x (A a)) / coordinate_transform_triple (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have h_loc_2086 : complement_jacobian ζ x g (fun a => coordinate_density_operator (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold complement_jacobian
    have hM : (Matrix.of fun a => ((d.factorial : L) / (coordinate_density_operator (u a) (A a)).exists_valuation_adapted_coordinates ζ x) •
        (coordinate_density_operator (u a) (A a)).prime_factors_at_chart ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, normalized_chart_prime_factors ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have height_bound_prod : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => coordinate_density_operator (u a) (A a), fun a => ⟨rfl, fun h => by simp [coordinate_density_operator] at h⟩, ?_, ?_⟩
  · rw [h_loc_2086]; exact mul_ne_zero height_bound_prod dif_105
  · rw [h_loc_2086, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (norm_bound_operator_action.pos (hc0 a)).ne') (norm_bound_operator_action.pos dif_105).ne',
      Real.log_prod fun a _ => (norm_bound_operator_action.pos (hc0 a)).ne']
    have hs : ∑ a, (local_value (fun y => -Real.log (norm_bound_operator_action y)) (x (A a)) -
        (Real.log 2 - Real.log (norm_bound_operator_action ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (norm_bound_operator_action (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
