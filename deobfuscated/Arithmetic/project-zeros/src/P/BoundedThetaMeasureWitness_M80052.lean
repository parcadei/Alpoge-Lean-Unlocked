module
public import P.ExistsAlgebraicallyClosedLift_M39853
public import P.ExistsSignOrderApproximation_M37430
public import P.InfinitePlaceErrorBound_M71394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {r n : ℕ}

structure BoundedThetaMeasureWitness (S : DerivationEmbeddingInvariance D) (n : ℕ) (σ : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → SignOrderData r) (δ : ℝ) where
  η : scalar_extension_condition_1 p W.M
  frobenius_scaling_of_admissible : η.transcendental_parameter_condition
  bounded_parameter_fibers : ∀ s : OnePoint (padic_matrix_set_transform p), bou_100 Z (η.exi_113 s)
  residue_dist_le : ∀ v : marked_geometric_fiber, dist (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η
  neg : ∀ B : FilteredNilpotentGenerators, -sign_weight p n σ - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η
  index_le_of_coeff_not_dvd : η.coefficient_bound_of_algebraic_independence ≤ sign_order_measure p n σ + δ
  gen : ∀ j, denominator_growth_condition p (y j) → ∀ v : marked_geometric_fiber, sign_order_pairing p n (y j) σ - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : marked_geometric_fiber, (v = none → denominator_growth_condition p (y j)) →
      sign_order_distance p n (y j) σ - δ ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v.exists_multiple_of_eigenvalue_mem p)) (optional_residue_weight S n (y j) Z v) η

variable (S : DerivationEmbeddingInvariance D) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} {σ : SignOrderData r}

def BoundedThetaMeasureWitness.polynomial_system {J : Type} {y : J → SignOrderData r} {δ : ℝ} (c : ThetaMeasureExtension S n σ Z y δ) :
    BoundedThetaMeasureWitness S n σ Z y δ :=
  ⟨c.η, c.frobenius_scaling_of_admissible, c.bounded_parameter_fibers, c.residue_dist_le, c.pos, c.neg, c.index_le_of_coeff_not_dvd, c.gen, c.con⟩

theorem nonempty_bounded_theta_measure_witness (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) (hσ : sign_order_condition_1 n σ)
    (h_loc_2414 : prime_sign_condition p σ) {J : Type} [Fintype J] (y : J → SignOrderData r) (hy : ∀ j, sign_order_condition_1 n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (BoundedThetaMeasureWitness S n σ Z y δ) := by
  exact (ArithmeticMatrixMeasure.exists_sign_order_approximation S hW hn int_109 hσ h_loc_2414 y hy hδ).map (BoundedThetaMeasureWitness.polynomial_system S)

theorem sign_order_family_bound_1 (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) (hσ : sign_order_condition_1 n σ)
    (h_loc_2414 : prime_sign_condition p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → SignOrderData r)
    (hy : ∀ v, sign_order_condition_1 n (y v)) (hy₀ : ∀ v, sign_order_condition_1 n (y₀ v)) (h_loc_13143 : ∀ v, denominator_growth_condition p (y₀ v))
    (weight_difference_bound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ h_loc_1138 : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (h_ne_zero_938 : ∀ v, (h_loc_1138 v).exists_multiple_of_eigenvalue_mem p = v)
    (h_loc_16416 : ∀ v, ℓ v = none → denominator_growth_condition p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, admissible_parameter (u v))
    (s : marked_geometric_fiber) :
    ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - sign_order_measure p n σ ≤
      matrix_family_bilinear_form (real_place_factor p N (fun v => optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v) ⊞₂ u v) (s.exists_multiple_of_eigenvalue_mem p))
        (optional_residue_weight S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ) - sign_order_measure p n σ with hL
  set hh : W.M.F := real_place_factor p N z (s.exists_multiple_of_eigenvalue_mem p) with h_loc_12741
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + isi_100 hh := by
    have := matrix_norm_nonneg hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + isi_100 hh) with h_arg_13908
  have hδ : 0 < δ := div_pos hε hK
  have h_le_6700 : (2 * (N.card : ℝ) + 1 + isi_100 hh) * δ = ε := by
    rw [h_arg_13908]; field_simp
  let analytic_jet_coordinates : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → SignOrderData r := Sum.elim y y₀
  have h_loc_7969 : ∀ j, sign_order_condition_1 n (analytic_jet_coordinates j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := nonempty_bounded_theta_measure_witness S hW hn int_109 hσ h_loc_2414 analytic_jet_coordinates h_loc_7969 hδ
  have hinj : Function.Injective (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective
  set N' : Finset (OnePoint (padic_matrix_set_transform p)) := N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) with hN'
  set z' : OnePoint (padic_matrix_set_transform p) → W.M.F := fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w) with hz'
  have h_loc_20426 : ∀ v, z' (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have ind_103 : ∀ v ∈ N, sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ - 2 * δ ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (weight_difference_bound v) (ℓ v) (h_loc_16416 v)
    have h2 := c.gen (Sum.inr v) (h_loc_13143 v) (h_loc_1138 v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := TranscendentalParameter.estimate_add_limit_le_translate (ξ := c.η) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z := optional_residue_weight S n (y v) Z (ℓ v))
      (z' := optional_residue_weight S n (y₀ v) Z (h_loc_1138 v))
    have h5 := TranscendentalParameter.estimate_add_limit_le_translate (ξ := c.η) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
      (z := optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (y₀ v) Z (h_loc_1138 v)) (z' := u v)
    simp only [analytic_jet_coordinates, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have h_loc_12608 : L - (2 * (N.card : ℝ) + 1) * δ ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z' c.η := by
    have hsum : ∑ v ∈ N, (sign_order_distance p n (y v) σ + sign_order_pairing p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) c.η := Finset.sum_le_sum ind_103
    have h_loc_18705 : TranscendentalParameter.PolynomialGrowthFiltration N' z' c.η = ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) c.η - c.η.coefficient_bound_of_algebraic_independence := by
      simp only [TranscendentalParameter.PolynomialGrowthFiltration, hN', Finset.sum_map, h_loc_20426]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have con_105 := c.index_le_of_coeff_not_dvd
    rw [h_loc_18705, hL]
    linarith
  have hle := (transcendental_submodule_condition p N' z').le c.η c.frobenius_scaling_of_admissible
  have hlo_133 := TranscendentalParameter.bilinear_form_le_specialization (ξ := c.η) (η := linear_relation_space p N' z') (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p))
  have hCf : (linear_relation_space p N' z').exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p)) = hh := by
    rw [finite_fiber_map_eq_modification]; rfl
  rw [hCf] at hlo_133
  have h_loc_19040 := c.residue_dist_le s
  have hlip := pairing_sub_profile_bound hh (c.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z s)
  rw [matrix_family_pairing_comm hh, matrix_family_pairing_comm hh] at hlip
  have h_loc_19254 := (abs_le.1 hlip).2
  have hm : isi_100 hh * dist (c.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (s.exists_multiple_of_eigenvalue_mem p))) (optional_residue_weight S n σ Z s) ≤ isi_100 hh * δ :=
    mul_le_mul_of_nonneg_left h_loc_19040 (matrix_norm_nonneg _)
  rw [matrix_family_pairing_comm]
  nlinarith [h_le_6700]


theorem sign_order_family_estimate_1 (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) (hσ : sign_order_condition_1 n σ)
    (h_loc_2414 : prime_sign_condition p σ) {g : ℝ} (hg : 1 ≤ g) (h_le_6612 : sign_order_weight_condition p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → SignOrderData r) (hy : ∀ j, sign_order_condition_1 n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : BoundedThetaMeasureWitness S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, matrix_family_bilinear_form u (theta_signed_value S n σ Z v) -
          isi_100 u * (√(2 * g * sign_order_measure p n σ / p) + δ) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) c.η := by
  classical
  have h_lt_593 : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have h_loc_10634 : (g' : ℝ) = g := Real.coe_toNNReal g h_lt_593.le
  have h_loc_14425 : g' ≠ 0 := by
    intro h0; rw [h0] at h_loc_10634; simp at h_loc_10634; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have polynomial_growth_of_matrix_bounds : t * g' = 1 := inv_mul_cancel₀ h_loc_14425
  have h_le_6537 : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, h_loc_10634]
  have h_loc_20095 : sign_order_condition_1 n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have h_loc_23959 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := h_le_6612 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul h_lt_593.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, polynomial_growth_of_matrix_bounds, one_mul]
  set G : ℝ := sign_order_distance p n σ σ with hG
  have h_le_7775 : ∀ v : marked_geometric_fiber, isi_100 (optional_residue_weight S n σ Z v) ^ 2 = G := fun v => by
    rw [← pairing_self_eq_norm_sq, pairing_residue_weights S hσ hσ int_109 v]
  have hne_106 : 0 ≤ G := by rw [← h_le_7775 none]; positivity
  set A : ℝ := √G with hA
  have h_ne_zero_861 : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : marked_geometric_fiber, isi_100 (optional_residue_weight S n σ Z v) = A := fun v => by
    rw [hA, ← h_le_7775 v, Real.sqrt_sq (matrix_norm_nonneg _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have analytic_geometry : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with prime_measure_eq_3
  have parameter_le : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) analytic_geometry))
  have h_le_523 : δ' ≤ 1 := min_le_left _ _
  have h_loc_22337 : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h_le_917 : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ analytic_geometry.ne'
  let analytic_jet_coordinates : Option J → SignOrderData r := fun o => o.elim (t • σ) y
  have h_loc_7969 : ∀ j, sign_order_condition_1 n (analytic_jet_coordinates j) := by
    rintro (_ | j)
    · exact h_loc_20095
    · exact hy j
  obtain ⟨c⟩ := ArithmeticMatrixMeasure.exists_sign_order_approximation S hW hn int_109 hσ h_loc_2414 analytic_jet_coordinates h_loc_7969 parameter_le
  exact ⟨BoundedThetaMeasureWitness.polynomial_system S (c.exists_algebraically_closed_lift S some (fun _ => rfl) h_loc_22337), fun u =>
    ArithmeticMatrixMeasure.infinite_place_error_bound S int_109 hσ c none rfl h_loc_20095 h_loc_23959 h_lt_593 h_le_6537 h_ne_zero_861 hnA parameter_le h_le_523 hδ h_le_917 u⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
