import P.ExistsSIntegerToValuationSubring_M63483
import P.TwiceAddTwoLePow_M59499

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)

namespace number_field_absolute_value_bound_2

theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_1 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_of_number_field (c k)]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : w_arith.V.EffectiveForm_1.Bounded_1 g P) (hg : g ≤ g') :
    w_arith.V.EffectiveForm_1.Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem polynomial_size_bounds_mono_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : PointedFieldExtension σ r} {g g' : ℕ} (h : 𝓛.Pol_100 g)
    (hg : g ≤ g') : 𝓛.Pol_100 g' :=
  ⟨h.1.trans hg, fun i => effective_form_bound_mono (h.2.1 i) hg, fun i => effective_form_bound_mono (h.2.2 i) hg⟩

theorem arithmetic_tuple_bound_mono {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') (hr : r ≤ r') : bounded_field_coordinates e' r' t := by
  obtain ⟨H, hH, exists_weighted_homogeneous_monic_relation, hc, exi_115⟩ := h
  exact ⟨H, hH, exists_weighted_homogeneous_monic_relation.trans he, fun α => (hc α).trans hr, exi_115⟩

theorem bounded_coordinates_of_zero {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : bounded_field_coordinates e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement_1.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem linear_independent_rows {k : Type} [Field k] {d : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (wed_100 : coordinate_frame_condition 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wed_100.1, Pi.zero_apply] at h0
  simpa using h0

theorem height_bound_of_local_bounds {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_loc_16021 : 0 ≤ J) (wed_100 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_ne_zero_861 : 0 ≤ A := le_trans (div_nonneg h_loc_16021 (by positivity)) wed_100
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_ne_zero_861 hs1
  have h_loc_2946 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_le_5179 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_height_bound {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (h_loc_5629 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (blo_104 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_loc_11165 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have first_period_eq : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have matrix_geometry_identity : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => h_loc_5629 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_loc_11165 first_period_eq
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem mul_height_le_quotient {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (blo_104 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast succ_mul_le_power hG
  push_cast at h1 blo_104
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := blo_104

theorem parameter_le_height {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (blo_104 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast le_iterated_power Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end number_field_absolute_value_bound_2

theorem relative_abc_fixed_degree_reduction_holds : relative_abc_fixed_degree_reduction := by
  intro special_linear local_measure_eq h_loc_17789 h_le_1577 h_loc_9780 h_loc_15655 h_loc_3028 h_loc_8905 h_loc_24266 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_arg_9844 hs hL h_arg_10105
    blo_104
  have h_le_2747 : 6 ≤ degree_cutoff d := number_field_absolute_value_bound_2.six_le_degree_cutoff d
  have h_loc_18780 : 16 * d ^ 2 ≤ degree_cutoff d := number_field_absolute_value_bound_2.sixteen_mul_sq_le_degree_cutoff d
  have h_le_66 : 4 * (n + 2) * degree_cutoff d ≤ adjusted_degree_complexity_bound d n L := (number_field_absolute_value_bound_2.polynomial_complexity_lower_bounds d n L).2
  have hS0 : 0 ≤ number_field_bound (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) k := le_trans zero_le_one ((special_linear k).2 _).1
  obtain ⟨h_loc_2800, hJ1⟩ := number_field_absolute_value_bound_2.parameter_le_height (number_field_absolute_value_bound_2.one_le_height_1 c) hS0 blo_104
  have h_loc_16021 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, projective_coefficient_polynomial k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact number_field_absolute_value_bound_2.bounded_coordinates_of_zero (t := projective_coefficient_polynomial k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg h_loc_16021 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, wed_100⟩ := h_loc_17789 k d 𝓛 c _ h_arg_9844
  obtain ⟨N, ξ, hN, hξ, h_loc_4271⟩ := h_loc_8905 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (degree_cutoff d) := le_max_left _ _
  have hg2 : degree_cutoff d ≤ max (2 ^ 2 ^ L) (degree_cutoff d) := le_max_right _ _
  have hsize' := number_field_absolute_value_bound_2.polynomial_size_bounds_mono_2 hsize hg1
  rcases h_le_1577 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_arg_9844 wed_100 fun i => number_field_absolute_value_bound_2.effective_form_bound_mono (hξ i) hg2 with
    hrel | h_mem_2144
  ·
    have h_loc_9611 := number_field_absolute_value_bound_2.degree_cutoff_complexity_bound local_measure_eq d n L
    exact number_field_absolute_value_bound_2.arithmetic_tuple_bound_mono hrel h_loc_9611
      (number_field_absolute_value_bound_2.mul_height_le_quotient h_loc_9611 (by linarith [number_field_absolute_value_bound_2.one_le_height_1 c]) hS0 blo_104)
  have hG := h_loc_4271 k F x₀ 𝓛.s v hd hx0 hx1 (number_field_absolute_value_bound_2.linear_independent_rows wed_100) h_mem_2144
  obtain ⟨r, h_loc_4366, c', x, V, A, f, hr, hsr, h_arg_12658, h_arg_5242, hc', h_loc_14065, h_arg_4827, hxf, hxP⟩ :=
    h_loc_9780 k d _ (degree_cutoff d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_arg_9844 wed_100 hξ hz
  have h_le_3681 : 2 * ((n : ℝ) + 2) * (degree_cutoff d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * degree_cutoff d : ℕ) : ℝ) ≤ (adjusted_degree_complexity_bound d n L : ℝ) := by exact_mod_cast h_le_66
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (degree_cutoff d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * exists_large_parameter_threshold x₀ - degree_cutoff d :=
    number_field_absolute_value_bound_2.height_bound_of_local_bounds hs h_loc_16021 h_arg_10105 h_le_3681
  have hG' : matrix_coordinate_bound x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_loc_3028 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (projective_coefficient_polynomial k d x₀) (ξ i) ≠ 0} => aeval (projective_coefficient_polynomial k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (projective_coefficient_polynomial k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (projective_coefficient_polynomial k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have h_loc_5629 : ∀ l, ht (x l) ≤ (degree_cutoff d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + degree_cutoff d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_loc_15655 k F d x₀ hd).2 _ P hP
  have h_diff_20 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * degree_cutoff d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := number_field_absolute_value_bound_2.sum_height_bound _ h_loc_5629 hcard h_le_2747 h_loc_18780 hJ1
  have matrix_geometry_identity : 2 * degree_cutoff d ≤ degree_cutoff d ^ 3 := by
    have e : degree_cutoff d ^ 3 = degree_cutoff d * degree_cutoff d * degree_cutoff d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul h_le_2747 h_le_2747))
  have hrel := h_loc_24266 k (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r h_loc_4366 c' x V A (ht x₀) (by omega)
    (number_field_absolute_value_bound_2.twice_add_two_le_pow d n L hL) hs hr (by omega) h_arg_12658
    (number_field_absolute_value_bound_2.polynomial_size_bounds_mono_2 h_arg_5242 (number_field_absolute_value_bound_2.double_cutoff_le_power d L)) h_loc_14065 (by rw [hc']; exact blo_104) hsum hG'
  rw [h_arg_4827] at hrel
  exact hrel

end w_arith.RelativeForm_1
