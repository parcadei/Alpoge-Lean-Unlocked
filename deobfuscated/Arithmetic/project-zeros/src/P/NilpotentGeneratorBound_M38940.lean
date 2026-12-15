module

public import P.ExistsAnnihilatorModPrincipal_M74048
public import P.UniformizationRowSum_M01645
public import P.UniformizationWithAuxiliaryMap_M80881
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem nilpotent_generator_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, com_125.nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ) {B : FilteredNilpotentGenerators} {G : characteristic_locus → Γ} (hG : B.Is G) {G' : characteristic_locus → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (witt_lift_matrix_condition W G) (witt_lift_matrix_condition W G') ≤ η₁) {F : characteristic_locus → σ → ZMod (p ^ n)} (hU : siegel_uniformization_1 (exi_114 F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, bou_100 G' y₁ ∧ dist y y₁ ≤ η₃) (h_mem_824 : ∃ y₀ : W.M.F, B.power_series_evaluation_condition y₀ ∧ dist y y₀ ≤ η₂)
    (h_le_6850 : ∃ z₀ : W.M.F, B.uniform_polynomial_criterion W z₀ ∧ dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (exists_annihilator_mod_principal W B ϱ (y ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, h_arg_6862⟩ := hy
  obtain ⟨y₀, hy₀, h_arg_14282⟩ := h_mem_824
  obtain ⟨z₀, hz₀, h_arg_8199⟩ := h_le_6850
  have h_loc_12697 := theta_relation_uniform_bound S hA h_loc_1054 hU hy₁ u φ
  generalize com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at h_loc_12697 ⊢
  generalize com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F = m at h_loc_12697 h_arg_8199 ⊢
  have ho := (FilteredNilpotentGenerators.adj_100 (W := W) B).smul ϱ
  have h_loc_16477 : exists_annihilator_mod_principal W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.double_translate_eq_self (ho.weighted_matrix_condition_add_2 ((FilteredNilpotentGenerators.adj_100 B).weighted_matrix_condition_smul_1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hy₀) ϱ)
      ((FilteredNilpotentGenerators.adj_100 B).weighted_matrix_condition_smul_1 (FilteredNilpotentGenerators.local_affine_relation hz₀) ϱ))
  have h_loc_6021 : ∀ a b : W.M.F, dist (exists_annihilator_mod_principal W B ϱ a) (exists_annihilator_mod_principal W B ϱ b) ≤ dist a b := fun a b => by
    unfold exists_annihilator_mod_principal
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = witt_lift_matrix_condition W G := hG.top
  have hswap : dist (ϱ • witt_lift_matrix_condition W G) (ϱ • witt_lift_matrix_condition W G') ≤ ϱ * η₁ := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (exists_annihilator_mod_principal W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • witt_lift_matrix_condition W G') ⊞₂ ϱ • B.exi_106 W) ≤ η₃ + ϱ * η₁ := by
    rw [← h_loc_12697]
    unfold exists_annihilator_mod_principal
    rw [htop]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ hswap)
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_arg_6862
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • witt_lift_matrix_condition W G') ⊞₂ ϱ • B.exi_106 W) (exists_annihilator_mod_principal W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold exists_annihilator_mod_principal
    rw [htop]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h_arg_6862
  have d3 : dist (exists_annihilator_mod_principal W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (by linarith)
    calc dist (exists_annihilator_mod_principal W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (exists_annihilator_mod_principal W B ϱ (y ⊞₂ m)) (exists_annihilator_mod_principal W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [h_loc_16477]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((h_loc_6021 _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (exists_annihilator_mod_principal W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • witt_lift_matrix_condition W G') ⊞₂ ϱ • B.exi_106 W)
    (exists_annihilator_mod_principal W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
