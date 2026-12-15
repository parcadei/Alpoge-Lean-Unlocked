module
public import P.SumLeBilinearFormFinsetSum_M68287
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.MeasurableSetBoundedAdjointIndices_M27585
public import P.OptionalResidueWeightComparison_M69079
public import P.SignOrderZero_M09000
public import P.FlatConditionTranspose_M03472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sign_order_data_le_restriction (L : Non_100 p n) {transform_compatible : SignOrderData r}
    (h_le_4603 : ∀ i j μ, μ ∈ real_parameter_region L.a → sign_order_data_of_two_families r L.a L.b L.c i j μ ≤ transform_compatible i j μ) :
    ∀ i j, ∀ μ ∈ ima_100 p, sign_order_data_of_two_families r L.a L.b L.c i j μ ≤ restrict_sign_order (real_parameter_region L.a) transform_compatible i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ real_parameter_region (L.a : ℝ)
  · simpa [restrict_sign_order, Set.indicator_of_mem hμ] using h_le_4603 i j μ hμ
  · simp [sign_order_data_of_two_families, Set.indicator_apply, hμ]

theorem initial_coefficient_ne_zero (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B) {j : ℕ} {μ : ℝ} (h_loc_5612 : μ ∉ real_parameter_region L.a)
    (hμB : μ ∈ B) (hj : j < L.Gen_100) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ h_loc_5612, if_pos ⟨by omega, hμB⟩]
  have h := L.cost_add_tail_le 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem coefficient_bound_outside_region (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B) {transform_compatible : SignOrderData r}
    (h_loc_10337 : ∀ i j μ, μ ∉ real_parameter_region L.a → transform_compatible i j μ = transform_compatible 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_le_995 : ∀ j μ, μ ∉ real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ transform_compatible 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ ima_100 p, sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ ≤ restrict_sign_order (bou_104 L.a B e) transform_compatible i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ bou_104 (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have h_loc_5612 : μ ∉ real_parameter_region (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [sign_order_data_of_real_set, restrict_sign_order, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, h_loc_10337 i j μ h_loc_5612]
      have hM := h_le_995 j μ h_loc_5612 hj (initial_coefficient_ne_zero L hB h_loc_5612 hμB hj)
      have hg0 : 0 ≤ growth_coordinate_locus L.a e μ := le_max_left _ _
      have h_le_2658 : growth_coordinate_locus L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have hlo_150 : PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ r / 2 := by
        simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : growth_coordinate_locus L.a e μ * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ μ * r / 2 := by
        calc growth_coordinate_locus L.a e μ * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ≤ growth_coordinate_locus L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hlo_150 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right h_le_2658 (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [sign_order_data_of_real_set, Set.indicator_apply, hμ]

theorem uniform_coefficient_estimate_1 (L : Non_100 p n) {B : Set ℝ} {transform_compatible : SignOrderData r}
    (h_loc_10337 : ∀ i j μ, μ ∉ real_parameter_region L.a → transform_compatible i j μ = transform_compatible 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_le_995 : ∀ j μ, μ ∉ real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ transform_compatible 0 j μ) :
    ∀ i j, ∀ μ ∈ ima_100 p, sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ ≤ restrict_sign_order (scale_set_transform L.a L.lo B) transform_compatible i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ scale_set_transform (L.a : ℝ) L.lo B
  · have h_loc_5612 : μ ∉ real_parameter_region (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [sign_order_data_of_bound_families, restrict_sign_order, Set.indicator_of_mem hμ]
    have analytic_polynomial_condition_of_special_linear : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.cost_add_tail_le m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.nonnegative_family_bound_at_c.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, analytic_polynomial_condition_of_special_linear hcj]
    · by_cases hj : j < L.Gen_100
      · rw [Real.toNNReal_le_iff_le_coe, h_loc_10337 i j μ h_loc_5612]
        have hM := h_le_995 j μ h_loc_5612 hj hc
        have hpos : 0 < μ := by linarith [L.two_le_lower_cutoff, (L.support_above_lo 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one j μ
        have computability_principle_3 : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.nonnegative_family_bound_at_c.2.2.2 j (by omega)]; rfl
        simp [hcj, analytic_polynomial_condition_of_special_linear hcj]
  · simp [sign_order_data_of_bound_families, Set.indicator_apply, hμ]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem joint_uniform_fiber_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (h_arg_13283 : siegel_uniformization_1 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : profile_set_condition L B) {transform_compatible : SignOrderData r}
    (h_loc_6215 : sign_order_condition_1 n transform_compatible) (h_le_4603 : ∀ i j μ, μ ∈ real_parameter_region L.a → sign_order_data_of_two_families r L.a L.b L.c i j μ ≤ transform_compatible i j μ)
    (h_loc_10337 : ∀ i j μ, μ ∉ real_parameter_region L.a → transform_compatible i j μ = transform_compatible 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_le_995 : ∀ j μ, μ ∉ real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ transform_compatible 0 j μ)
    (s : marked_geometric_fiber) (u : ℕ → marked_geometric_fiber) :
    (fiber_measure_vector S L B Z s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ⊞₂ optional_residue_weight S n transform_compatible Z₁ s =
      (fiber_measure_vector S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ real_place_factor p N (fun _ => (0 : W.M.F)) (s.exists_multiple_of_eigenvalue_mem p)) ⊞₂ optional_residue_weight S n transform_compatible Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have weight_le : MeasurableSet B := hB.1
  have hZ' : siegel_uniformization_1 fun ω => (Z ω + Z₁ ω, Z₁ ω) := ResidueLinearAlgebra.siegel_uniformization_unit_shear (A := Z) (B := Z₁) h_arg_13283
  have hei_109 : ∀ e ∈ sca_112 L.a L.lo,
      optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z (u e) ⊞₂ optional_residue_weight S n (GaloisPrimeMeasure.restrict_sign_order (bou_104 L.a B e) transform_compatible) Z₁ (u e) =
        optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          optional_residue_weight S n (GaloisPrimeMeasure.restrict_sign_order (bou_104 L.a B e) transform_compatible) Z₁ (u e) := fun e _ =>
    GaloisPrimeMeasure.optional_residue_weight_comparison S (ContinuousIntegrals_1.sign_order_of_measurable_set L weight_le e)
      (GaloisPrimeMeasure.sign_order_restrict (GaloisPrimeMeasure.measurable_set_bounded_adjoint_indices weight_le e) h_loc_6215)
      (GaloisPrimeMeasure.coefficient_bound_outside_region L hB h_loc_10337 hc₀ h_le_995 e) h_arg_13283 (u e)
  rw [ContinuousMeasureTheory_1.finite_point_modification_zero_1, MetricCone.box_zero_eq_top, MetricCone.box_zero_eq_top,
    GaloisPrimeMeasure.prime_measure_transform_comparison S hW hn L hB h_loc_6215 h_loc_10337 h_arg_13283 s u,
    GaloisPrimeMeasure.prime_measure_transform_comparison S hW hn L hB h_loc_6215 h_loc_10337 hZ' s u,
    GaloisPrimeMeasure.optional_residue_weight_comparison S (ContinuousIntegrals_1.sign_order_of_nonnegative_profile L)
      (GaloisPrimeMeasure.sign_order_restrict (GaloisPrimeMeasure.measurable_parameter_region _) h_loc_6215) (GaloisPrimeMeasure.sign_order_data_le_restriction L h_le_4603) h_arg_13283 s,
    GaloisPrimeMeasure.optional_residue_weight_comparison S (ContinuousIntegrals_1.sign_order_of_measurable L weight_le)
      (GaloisPrimeMeasure.sign_order_restrict (GaloisPrimeMeasure.measurable_set_scale_transform weight_le) h_loc_6215)
      (GaloisPrimeMeasure.uniform_coefficient_estimate_1 L h_loc_10337 hc₀ h_le_995) h_arg_13283 s,
    finset_sum_character_congr_1 hei_109]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
