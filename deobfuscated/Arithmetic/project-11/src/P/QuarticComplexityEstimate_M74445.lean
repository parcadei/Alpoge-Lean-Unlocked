import P.PowLeGeneratorStep_M88757
import P.EvalWittEqAevalFrobenius_M34083
import P.IntegralPolynomialModelProperty_M85731

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.number_field_polynomial_criterion
open w_arith Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem quartic_complexity_estimate {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (exists_weighted_homogeneous_monic_relation : ∀ d N n k a a' κ E s self_pairing_eq_one_of_not_isomorphic : ℕ,
      self_pairing_eq_one_of_not_isomorphic ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + self_pairing_eq_one_of_not_isomorphic ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    ArithmeticPolynomials.arithmetic_polynomial_condition_6 G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨self_pairing_eq_one_of_not_isomorphic, h_ne_93, hD⟩ :=
    NumberFieldPolynomials_7.FiltrationBreakpoints.quartic_arithmetic_bound d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at h_ne_93
  have hk₀ := (exists_weighted_homogeneous_monic_relation d N n k a a' κ E _ self_pairing_eq_one_of_not_isomorphic h_ne_93).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_monic_17 hsurj hτ eval2_smul_of_is_homogeneous h_loc_5765 h_ne_zero_669 hγ
    x hx
  obtain ⟨-, -, -, h_loc_22416, -⟩ := integral_polynomial_model_property p K (m + 1)
  have val_151 : 1 ≤ k' := by omega
  have h_le_515 : k ≤ k' := by omega
  have h_ne_93 : (self_pairing_eq_one_of_not_isomorphic : ℝ) ≤ k' := by exact_mod_cast (show self_pairing_eq_one_of_not_isomorphic ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have complex_derivative_eq : (d * (k + (E * N + κ * a' + k) + E) + self_pairing_eq_one_of_not_isomorphic : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + self_pairing_eq_one_of_not_isomorphic ≤ k' by omega)
  have h_loc_1940 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_lt_1251 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have exc_101 : 0 ≤ t := (h_le_4907 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold height_bound_with_error.is_adapted_family.weighted_witt_fraction_bound at h_loc_5765
  choose 𝒳 h_arg_232 h_arg_711 hloc form h_loc_20204 h_arg_11283 h_arg_4 using h_loc_5765
  set τ' := fun q : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → Pol_101 K (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set rational_matrix_point_condition := associated_submodule_2 p K (m + 1) k' (ArithmeticPolynomials.WittPolynomials.witt_rational_substitution p K (m + 1) den num e u a E
      mon) with log_size_le
  set Z := fun j => null p K (m + 1) k' (ArithmeticPolynomials.WittPolynomials.witt_rational_substitution p K
      (m + 1) den num e u a E mon) τ' γ U j with int_109
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) x Q = 0 := hx
  set minpoly_estimate := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with h_loc_1919
  set AnalyticActionHypotheses := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with h_le_452
  set general_linear_norm_condition := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with h_mem_1589
  set OrbitChartFamily := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with h_le_6269
  set ub := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with valuation_polynomial_data
  set representation_bound := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
    (rename (fun l => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl l))
        (map (height_bound_with_error.is_adapted_family.witt_component_hom K m) (den i))) with h_arg_6553
  set finite_feature_condition := fun i : Fin d => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
    (rename (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl (e s)))
        (form i)) with h_arg_2508
  set P := fun i : Fin d => IntegralPolynomialModel.torus_approximation_of_linear_maps p K (m + 1)
      (ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have h_loc_10578 : U 0 () = ∏ i, general_linear_norm_condition i := by simp only [hU, h_mem_1589, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, OrbitChartFamily i) ^ Γ j := fun j => by
    simp only [hU, h_le_6269, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) (i : Fin d),
      disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ weight_filtration_1 p _ K 1 1 :=
    fun l i => height_bound_with_error.is_adapted_family.lifted_variable_mem_weight_filtration_one m 1 (l, i) zero_le_one
  have h_loc_1030 : ∀ (l : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ) (i : Fin d),
      disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K (X (l, i)) ∈ weight_filtration_1 p _ K τ'
              (τ l) :=
    fun l i => height_bound_with_error.is_adapted_family.lifted_variable_mem_weight_filtration_one m τ' (l, i) (h_le_4907 l)
  have h_mem_2154 : ∀ i, representation_bound i ∈ weight_filtration_1 p
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine IntegralPolynomialModel.weight_filtration_mono_of_le ?_ (height_bound_with_error.is_adapted_family.mem_weight_filtration_of_total_degree m
      (rename (fun l => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl l))
          (map (height_bound_with_error.is_adapted_family.witt_component_hom K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((height_bound_with_error.is_adapted_family.bivariate_total_degree_map_le (height_bound_with_error.is_adapted_family.witt_component_hom K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have h_mem_1781 : ∀ i, representation_bound i ∈ weight_filtration_1 p
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine IntegralPolynomialModel.weight_filtration_mono_of_le ?_ (height_bound_with_error.is_adapted_family.mem_weight_filtration_of_total_degree m
      (rename (fun l => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl l))
          (map (height_bound_with_error.is_adapted_family.witt_component_hom K m) (den i))) τ' t exc_101 fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((height_bound_with_error.is_adapted_family.bivariate_total_degree_map_le (height_bound_with_error.is_adapted_family.witt_component_hom K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) exc_101
  have h_mem_2533 : ∀ i, finite_feature_condition i ∈ weight_filtration_1 p
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine IntegralPolynomialModel.weight_filtration_mono_of_le ?_ (height_bound_with_error.is_adapted_family.mem_weight_filtration_of_total_degree m
      (rename (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_arg_11283 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have h_mem_2532 : ∀ i, finite_feature_condition i ∈ weight_filtration_1 p
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine IntegralPolynomialModel.weight_filtration_mono_of_le ?_ (height_bound_with_error.is_adapted_family.mem_weight_filtration_of_total_degree m
      (rename (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t exc_101 fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_arg_11283 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) exc_101
  have hR1 : ∀ i, minpoly_estimate i - AnalyticActionHypotheses i * representation_bound i ∈ rational_matrix_point_condition :=
      fun i => ArithmeticPolynomials.WittPolynomials.coordinate_product_bound den num e u a E mon m k' val_151 i
  have h_le_389 : ∀ i, general_linear_norm_condition i - ub i ^ a * minpoly_estimate i ^ E ∈ rational_matrix_point_condition :=
    fun i => ArithmeticPolynomials.WittPolynomials.coordinate_power_product_bound den num e u a E mon m k' val_151 i
  have hPdeg : ∀ i (ω : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ weight_filtration_1 p (fun _ : α ⊕ β => m + 1) K (ω ∘ ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i) c →
        P i A ∈ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K ω c :=
    fun i => (h_loc_22416 (ArithmeticPolynomials.WittPolynomials.sum_index_at i)
        (ArithmeticPolynomials.WittPolynomials.sum_index_injective i)).1
  have h_loc_3838 : ∀ i,
      (associated_submodule_2 p K (m + 1) k (IntegralPolynomialModel.right_witt_coordinate_lift p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ rational_matrix_point_condition :=
    fun i => (Submodule.map_mono (IntegralPolynomialModel.associated_submodule_mono_3 h_le_515 _)).trans
      (ArithmeticPolynomials.WittPolynomials.map_torus_approximation den num e u a E mon (m + 1) k' h_loc_22416 i)
  have h_loc_5735 : ∀ i (M : Submodule K (Pol_101 K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * weight_filtration_1 p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * weight_filtration_1 p
              (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have h_loc_8727 : ∀ i, P i (IntegralPolynomialModel.sum_variable_polynomial p K (m + 1) (β := β) (den i)) = representation_bound i :=
      fun i => by
    rw [height_bound_with_error.is_adapted_family.sum_coordinate_succ]
    exact ArithmeticPolynomials.WittPolynomials.torus_approximation_sum_index (m + 1) h_loc_22416 i Sum.inl _
  have h_loc_14659 : ∀ i, P i (IntegralPolynomialModel.left_variable p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [height_bound_with_error.is_adapted_family.left_coordinate_inclusion, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (ArithmeticPolynomials.WittPolynomials.torus_approximation_sum_index (m + 1) h_loc_22416 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have h_loc_15897 : ∀ i, P i (disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) (form i))) = finite_feature_condition i :=
    fun i => ArithmeticPolynomials.WittPolynomials.torus_approximation_sum_index (m + 1) h_loc_22416 i _ _
  have h_loc_19596 : ∀ i, V i ≤ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (h_arg_232 i hQ))
  have h_le_6240 : ∀ i, V i ≤ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (h_arg_711 i hQ))
  have h_loc_14472 : ∀ q : Fin d → Pol_101 K
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, minpoly_estimate i ^ E * q i ∈ Z 1 := by
    intro q hq
    have h_ne_zero_1187 : ∀ i, q i ∈ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k :=
      fun i => h_loc_19596 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ weight_filtration_1 p
        (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k ∧
        minpoly_estimate i ^ E * q i - general_linear_norm_condition i * B ∈ rational_matrix_point_condition * weight_filtration_1 p
            (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have h_loc_17548 : P i Q = q i := hQq
      obtain ⟨B, hB, h_arg_9547⟩ := hloc i Q hQ
      have h_loc_24806 : P i B ∈ weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, h_loc_24806, ?_⟩
      have hrel : representation_bound i ^ E * (q i - ub i ^ a * P i B) ∈ rational_matrix_point_condition * weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k := by
        have h1 := h_loc_5735 i _ k _ h_arg_9547
        simp only [map_mul, map_pow, map_sub] at h1
        rw [h_loc_8727, h_loc_14659, h_loc_17548] at h1
        exact mul_le_mul' (h_loc_3838 i) le_rfl h1
      have hx1 : minpoly_estimate i ∈ weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 (N + 1) :=
        IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith) (hX1 _ i)
      have hy1 : AnalyticActionHypotheses i * representation_bound i ∈ weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 (N + 1) :=
        IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith) (mul_mem_weight_filtration_add_2 (hX1 _ i) (h_mem_2154 i))
      have ten_101 := height_bound_with_error.is_adapted_family.pow_sub_pow_mem_weight_filtration (M := rational_matrix_point_condition) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith) (h_ne_zero_1187 i)) ?_
        exact IntegralPolynomialModel.weight_filtration_mono_of_le (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX1 _ i) a) h_loc_24806)
      have e1 : minpoly_estimate i ^ E * q i - general_linear_norm_condition i * P i B =
          (minpoly_estimate i ^ E - (AnalyticActionHypotheses i * representation_bound i) ^ E) * (q i - ub i ^ a * P i B) +
            (representation_bound i ^ E * (q i - ub i ^ a * P i B)) * AnalyticActionHypotheses i ^ E -
              (general_linear_norm_condition i - ub i ^ a * minpoly_estimate i ^ E) * P i B := by ring
      have h_loc_13491 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact IntegralPolynomialModel.mem_mul_filtration_mono le_rfl
          (by linarith) (IntegralPolynomialModel.weight_filtration_mul_mem ten_101 hdiff)
      · exact IntegralPolynomialModel.mem_mul_filtration_mono le_rfl
          (by linarith) (IntegralPolynomialModel.weight_filtration_mul_mem hrel (pow_mem_weight_filtration_4 (hX1 _ i) E))
      · exact IntegralPolynomialModel.mem_mul_filtration_mono le_rfl
          (by linarith) (IntegralPolynomialModel.weight_filtration_mul_mem
              (IntegralPolynomialModel.mem_mul_weight_filtration le_rfl (h_le_389 i)) h_loc_24806)
    choose B hB h_loc_22259 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := height_bound_with_error.is_adapted_family.prod_mem_and_sub_prod_mem (M := rational_matrix_point_condition) Finset.univ (fun i => minpoly_estimate i ^ E * q i)
        (fun i => general_linear_norm_condition i * B i) hc0
      (fun i _ => IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith)
          (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX1 _ i) E) (h_ne_zero_1187 i)))
      (fun i _ => IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith) (mul_mem_weight_filtration_add_2 (hX1 _ i) (hB i)))
          (fun i _ => h_loc_22259 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have h_mem_767 : ∏ i, general_linear_norm_condition i * B i ∈
        Submodule.span K {∏ i, general_linear_norm_condition i} * weight_filtration_1 p
            (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine IntegralPolynomialModel.polynomial_atlas_iteration (j := 0) ?_ ?_ ?_
    · have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ (fun i => minpoly_estimate i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        IntegralPolynomialModel.weight_filtration_mono_of_le (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX1 _ i) E) (h_ne_zero_1187 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact IntegralPolynomialModel.weight_filtration_mono_of_le hA1 h1
    · have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ (fun i => minpoly_estimate i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          IntegralPolynomialModel.weight_filtration_mono_of_le (le_of_eq
              (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_1030 _ i) E) (h_le_6240 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact IntegralPolynomialModel.weight_filtration_mono_of_le h_ne_zero_669 h1
    · intro f
      cases f
      rw [h_loc_10578]
      have e2 : ∏ i, minpoly_estimate i ^ E * q i =
          ∏ i, general_linear_norm_condition i * B i + (∏ i, minpoly_estimate i ^ E * q i - ∏ i, general_linear_norm_condition i * B i) := by ring
      rw [e2]
      refine add_mem (IntegralPolynomialModel.mem_mul_filtration_mono (le_sup_left.trans le_sup_left) ?_ h_mem_767)
        (IntegralPolynomialModel.mem_mul_filtration_mono (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
        linarith
      · linarith
  have h_mem_2266 : ∀ i, representation_bound i ^ E * finite_feature_condition i ^ a' ∈
      (V i ⊔ rational_matrix_point_condition) * weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := h_loc_5735 i _ k _ (h_arg_4 i)
    simp only [map_mul, map_pow] at h1
    rw [h_loc_8727, h_loc_15897, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (h_loc_3838 i)) le_rfl h1
  have h_mem_1973 : ∏ i, minpoly_estimate i ^ E * (representation_bound i ^ E * finite_feature_condition i ^ a') ∈
      (Z 1 ⊔ rational_matrix_point_condition) * weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := height_bound_with_error.is_adapted_family.polynomial_subspace_family_bound V rational_matrix_point_condition (Z 1) (fun i => minpoly_estimate i ^ E)
        (fun i => representation_bound i ^ E * finite_feature_condition i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) matrix_comparison_of_local_data hc₁ h_loc_1940
      (fun i => (h_loc_19596 i).trans (IntegralPolynomialModel.weight_filtration_mono_of_le (by
        have := mul_nonneg h_loc_1940 lie_103
        have := mul_nonneg h_loc_8506 h_lt_1251
        linarith)))
      (fun i => IntegralPolynomialModel.weight_filtration_mono_of_le (le_of_eq (by ring)) (pow_mem_weight_filtration_4 (hX1 _ i) E))
      h_loc_14472 h_mem_2266
      (fun i => IntegralPolynomialModel.weight_filtration_mono_of_le (by linarith)
          (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_mem_2154 i) E) (pow_mem_weight_filtration_4 (h_mem_2533 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, minpoly_estimate i ^ E * representation_bound i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with h_loc_16547
  set elliptic_quotient_parameter := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with h_loc_23247
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, OrbitChartFamily i' ^ Γ i else finite_feature_condition i ^ a'
        with hF'
  have h_loc_17466 : ∀ i, finite_feature_condition i = ∑ j, α' i j • disjoint_average_norm_dist_bounds p
      (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (rename (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
      (rename (fun s => ArithmeticPolynomials.WittPolynomials.sum_index_at (μ := μ) i (Sum.inl (e s))) F))
          (ArithmeticPolynomials.WittPolynomials.homogeneous_eq_sum_monomials mon h_monic_17 hsurj (h_arg_11283 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_mem_777 : ∀ b i, ℓ b i - (tt b i * finite_feature_condition i + OrbitChartFamily i * elliptic_quotient_parameter b i) ∈ rational_matrix_point_condition := fun b i => by
    rw [h_loc_17466 i]
    simp only [hℓ, h_loc_23247]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (ArithmeticPolynomials.WittPolynomials.parameter_coordinate_bound den num e u a E mon m
        k' val_151 i (b i) j)
  have h_ne_zero_817 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have h_loc_16705 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have h_loc_904 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [h_ne_zero_817]; linarith
  have h_mem_12 : g ∈ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ (fun i => minpoly_estimate i ^ E * representation_bound i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      IntegralPolynomialModel.weight_filtration_mono_of_le (le_of_eq
          (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX1 _ i) E) (pow_mem_weight_filtration_4 (h_mem_2154 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact IntegralPolynomialModel.weight_filtration_mono_of_le (by rw [h_ne_zero_817]; linarith) h1
  have h_loc_17797 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (IntegralPolynomialModel.weight_filtration_mono_of_le h_loc_904 (hX1 _ i))
  have h_loc_3740 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ weight_filtration_1 p _ K 1 self_pairing_eq_one_of_not_isomorphic ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, OrbitChartFamily i) ^ Γ j} ⊔ rational_matrix_point_condition ⊔ Submodule.span K {F' b j}) *
        weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 self_pairing_eq_one_of_not_isomorphic :=
    fun b => hD p K (height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d) (m + 1) rational_matrix_point_condition g finite_feature_condition (ℓ b) (tt b) OrbitChartFamily
        (elliptic_quotient_parameter b) h_mem_12 fun i =>
      ⟨IntegralPolynomialModel.weight_filtration_mono_of_le (by rw [h_ne_zero_817]; linarith) (h_mem_2533 i), h_loc_17797 b i true,
        IntegralPolynomialModel.weight_filtration_mono_of_le h_loc_904 (hX1 _ i), IntegralPolynomialModel.weight_filtration_mono_of_le h_loc_904 (hX1 _ i),
            h_loc_17797 b i false, h_mem_777 b i⟩
  have h_mem_1895 : g ∈ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ (fun i => minpoly_estimate i ^ E * representation_bound i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mul_mem_weight_filtration_add_2 (IntegralPolynomialModel.weight_filtration_mono_of_le (mul_le_mul_of_nonneg_left (hτ _).2 h_loc_1940) (pow_mem_weight_filtration_4
            (h_loc_1030 _ i) E))
          (pow_mem_weight_filtration_4 (h_mem_1781 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have h_loc_10386 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j h_loc_2026
    have exists_normalized_moment_derivative : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with h_finite_2
    set has_scaled_derivative_denominators : ℝ := (a' : ℝ) * (t * κ) with h_loc_4856
    have analytic_geometry : 0 ≤ has_scaled_derivative_denominators := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, OrbitChartFamily i' ^ Γ i
        else finite_feature_condition i ^ a') ∈ weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else has_scaled_derivative_denominators) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h_mem_347 : ℓ b i ∈ weight_filtration_1 p
            (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (IntegralPolynomialModel.weight_filtration_mono_of_le (eval2_smul_of_is_homogeneous (b i) j) (h_loc_1030 _ i))
        have h1 := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul (Finset.univ.erase i) (fun i' => OrbitChartFamily i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => pow_mem_weight_filtration_4 (h_loc_1030 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_347 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact pow_mem_weight_filtration_4 (h_mem_2532 i) a'
    have height_bound_prod := height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration_mul Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else has_scaled_derivative_denominators)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else has_scaled_derivative_denominators) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * has_scaled_derivative_denominators := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else has_scaled_derivative_denominators) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + has_scaled_derivative_denominators) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have h_mem_1180 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [h_finite_2]
        push_cast [Nat.cast_sub exists_normalized_moment_derivative]
        ring
    have h_loc_13702 := hγ j h_loc_2026
    push_cast at h_loc_13702
    have h_loc_9808 : (d : ℝ) * has_scaled_derivative_denominators = d * a' * t * κ := by rw [h_loc_4856]; ring
    refine IntegralPolynomialModel.weight_filtration_mono_of_le ?_ (mul_mem_weight_filtration_add_2 h_mem_1895 height_bound_prod)
    linarith [hsum, h_mem_1180, h_loc_13702, h_loc_9808]
  have exists_residue_derivation_bounds : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ rational_matrix_point_condition) * weight_filtration_1 p
          (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, minpoly_estimate i ^ E * (representation_bound i ^ E * finite_feature_condition i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact h_mem_1973
    | succ j ih =>
      intro hj
      have h_loc_2026 : j < d := hj
      have ih1 := (ih h_loc_2026.le).1
      obtain ⟨exists_weighted_homogeneous_monic_relation, hlo_136⟩ := h_loc_3740 b ⟨j, h_loc_2026⟩
      have hle : (Submodule.span K {(∏ i, OrbitChartFamily i) ^ Γ j} ⊔ rational_matrix_point_condition ⊔ Submodule.span K {F' b j}) *
            weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 self_pairing_eq_one_of_not_isomorphic ≤
          (Submodule.span K {(∏ i, OrbitChartFamily i) ^ Γ j} ⊔ rational_matrix_point_condition ⊔ Z (j + 1)) *
            weight_filtration_1 p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (IntegralPolynomialModel.weight_filtration_mono_of_le h_ne_93)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (IntegralPolynomialModel.weight_filtration_mono_of_le h_ne_93)
        · exact (height_bound_with_error.is_adapted_family.weight_filtration_span_mul_le ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (IntegralPolynomialModel.weight_filtration_mono_of_le complex_derivative_eq))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine IntegralPolynomialModel.polynomial_atlas_iteration (j := j + 1) (IntegralPolynomialModel.weight_filtration_mono_of_le h_ne_93 exists_weighted_homogeneous_monic_relation)
            (h_loc_10386 b j h_loc_2026) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hlo_136
      exact ⟨IntegralPolynomialModel.mem_mul_weight_filtration hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have h_loc_16563 : ∀ l, ev K (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) x
      (disjoint_average_norm_dist_bounds p (fun _ : height_bound_with_error.is_adapted_family.polynomial_relation_index α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [ArithmeticPolynomials.WittPolynomials.eval_witt_eq_aeval_frobenius, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with has_matrix_derivative_at_ratio | exists_normalized_moment_derivative
  · subst has_matrix_derivative_at_ratio
    exfalso
    have h1 := hx' 1 (IntegralPolynomialModel.polynomial_atlas_iteration (j := 0) (IntegralPolynomialModel.one_mem_weight_filtration_1
        (Nat.cast_nonneg _))
      (IntegralPolynomialModel.one_mem_weight_filtration_1 (by simpa using h_ne_zero_669)) fun f => by
        cases f
        rw [h_loc_10578, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : Pol_101 K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ rational_matrix_point_condition) * weight_filtration_1 p _ K 1 (k' : ℝ) :=
          IntegralPolynomialModel.weight_filtration_span_bound_1 ⊥ rational_matrix_point_condition (IntegralPolynomialModel.one_mem_weight_filtration_1 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact IntegralPolynomialModel.mem_mul_filtration_mono le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have dif_105 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← dif_105]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply h_loc_20204 i
    rw [ArithmeticPolynomials.WittPolynomials.homogeneous_eq_sum_monomials mon h_monic_17 hsurj (h_arg_11283 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have height_bihomogeneous_le : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra szp_100
    push Not at szp_100
    have h_loc_618 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← szp_100 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_loc_15541 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_loc_15541]
      exact h_loc_618
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using height_bihomogeneous_le
  have exi_115 := hx' _ ((exists_residue_derivation_bounds b d le_rfl).2 exists_normalized_moment_derivative)
  have upper_half_plane_twist : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, OrbitChartFamily i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [upper_half_plane_twist, hg, map_mul, map_prod, map_prod] at exi_115
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) exi_115
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [h_loc_1919]
      rw [h_loc_16563]
      exact pow_ne_zero _ (hnz i).1
    · simp only [h_arg_6553]
      rw [ArithmeticPolynomials.WittPolynomials.eval_witt_eq_aeval_frobenius, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [ArithmeticPolynomials.WittPolynomials.witt_eval_frobenius] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, h_loc_16563]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [h_le_6269]
      rw [h_loc_16563]
      exact pow_ne_zero _ (hnz i').2.2.1

end ExplicitBounds_1.NumberFieldPolynomials_7.number_field_polynomial_criterion
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith NumberFieldPolynomials_7.number_field_polynomial_criterion

theorem IntegralMatrixEstimates.arithmetic_polynomial_integral_matrix_witness : IntegralMatrixWitness ArithmeticPolynomials.arithmetic_polynomial_condition_6 := fun _ _ _ h =>
  quartic_complexity_estimate (degree_product_le_growth_1 h) (combined_degree_le_growth h)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
