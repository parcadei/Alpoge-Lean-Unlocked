import P.ExistsGeometricBoundOfGenerators_M50478

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module CategoryTheory AlgebraicGeometry ComplexTorusAction Filter MonObj
open AbelianSetting_1 (Ground_1 AbelianVariety_1)
open AbelianSetting_1.AbelianVariety_1

namespace height_representation_and_dense_point_condition

variable {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ}

private def exists_curve_derivation_bound (c : A.AffineRatioCover m) : AffineRatioCover A.underlying_abelian_variety.to_abelian_variety_2.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def adapted_coordinate_lift (P : A.is_adapted_family) : WittCoordinateLift A.underlying_abelian_variety.to_abelian_variety_2 (RingHom.id K) := Additive.ofMul P

private theorem exists_abelian_uniformization_2 (A : AbelianVariety_1 K) : ∃ (ε : Alg_100 →+* ℂ) (U : _) (t : Fin (dim A.underlying_abelian_variety.to_abelian_variety_2) → _)
    (u : _ →+ WittCoordinateLift _ (ε.comp (algebraMap K Alg_100))), AbelianUniformizationCondition (X := A.underlying_abelian_variety.to_abelian_variety_2) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (Alg_100 →+* ℂ) := ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting_1.differential_membership_iff.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K Alg_100))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem le_abs_of_mul_le {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem preserves_edge_data_nsmul (un : ideal_class_condition_4) (rules : dedekind_integrality_condition_17) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : ComplexTorusAction g k Γ} {a : V (Fin g)} (fixed : Y.preserves_edge_data a) (j : ℕ) : Y.preserves_edge_data (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : chain_of_injective_reindexing (0 : auxiliary_index_type (Fin g)) = 0 := by ext <;> simp [chain_of_injective_reindexing]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem exists_affine_ratio_cover_witness (un : ideal_class_condition_4) (field : polarized_period_relations) (free : ideal_norm_condition_3) (compare : operator_matrix_transport_and_adjoint)
    (rules : dedekind_integrality_condition_17) (lift : dedekind_prime_ideal_condition_2) (law : dedekind_arithmetic_condition_71) (geometric_compatibility : number_field_ideal_factorization_condition) (point : valuation_lift_with_prescribed_residue)
    (limit : dedekind_number_ring_condition) (X : A.AffineRatioCover m) (P : A.is_adapted_family) : ∃ q, X.affine_ratio_height_bound P q := by
  obtain ⟨ε, U, t, u, hu⟩ := exists_abelian_uniformization_2 A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (exists_curve_derivation_bound X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨exists_bounded_rational_representation, ne, -⟩ := geometric_compatibility K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (adapted_coordinate_lift P) hY
  have index := index_ne_zero_and_le_finrank (K := K) (e := ε)
  have torsion_action_of_projective_commutation := preserves_edge_data_nsmul un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, is_etale_polynomial_presentation (ε.comp (algebraMap K Alg_100)) w (Z.embedding_comparison_of_local_bounds · (j • a)) ∧
      X.height_1 (P ^ j) + X.height_1 (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := exists_affine_ratio_coordinates X (P ^ j)
    obtain ⟨x', hx'⟩ := exists_affine_ratio_coordinates X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [height_eq_normalized_log_height X hx, height_eq_normalized_log_height X hx', e]
    field_simp
  choose w hw h_loc_7383 using key
  obtain ⟨mul_mem_both, exists_bounded_polynomial_constant, affine_lie_morphism_of_torsion_fixed⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := affine_lie_morphism_of_torsion_fixed _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (torsion_action_of_projective_commutation j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.exi_130 (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [theta_series_summand]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.embedding_comparison_of_local_bounds (theta_series_summand 4 Y.Ω) index.1 exists_bounded_rational_representation mul_mem_both ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (theta_series_summand 4 Y.Ω) Z.embedding_comparison_of_local_bounds index.1 mul_mem_both exists_bounded_rational_representation exists_bounded_polynomial_constant
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (torsion_action_of_projective_commutation j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (torsion_action_of_projective_commutation j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := le_abs_of_mul_le d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := le_abs_of_mul_le d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [h_loc_7383 j, hD]
  ring

end height_representation_and_dense_point_condition

theorem differential_membership_iff : ideal_class_condition_4 → polarized_period_relations → ideal_norm_condition_3 → operator_matrix_transport_and_adjoint → dedekind_integrality_condition_17 → dedekind_prime_ideal_condition_2 → dedekind_arithmetic_condition_71 → number_field_ideal_factorization_condition →
    valuation_lift_with_prescribed_residue → dedekind_number_ring_condition → AbelianSetting_1.height_representation_and_dense_point_condition :=
  fun un field free compare rules lift law geometric_compatibility point limit =>
    ⟨fun _ _ A => ⟨height_representation_and_dense_point_condition.exists_affine_ratio_cover A, fun P => ⟨height_representation_and_dense_point_condition.subset_homogeneous_submodule P, fun _ X =>
      ⟨height_representation_and_dense_point_condition.exists_affine_ratio_coordinates X P, fun _ hy => height_representation_and_dense_point_condition.height_eq_normalized_log_height X hy,
        height_representation_and_dense_point_condition.exists_affine_ratio_cover_witness un field free compare rules lift law geometric_compatibility point limit X P⟩⟩⟩,
      height_representation_and_dense_point_condition.theta_index_pattern_dense_adapted_family⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
