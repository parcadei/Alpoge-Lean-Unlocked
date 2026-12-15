module

public import P.ArithmeticScaleBounds_M90874
public import P.LargeScaleUniformEstimate_M53687

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.FiltrationMatrices

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.BlockNormalForm

theorem bounded_filtration_smul_1 {L : Type*} [CompleteValuedLattice L] {y : Mri_100 L} {r R : ℝ} (hy : filtration_level_condition y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).BoundedFiltration R := by
  have hw : y.BoundedFiltration r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem dist_filtration_le_1 {K : Type} [Field K] {M : Fin_101.{0} K} (hM : paired_integrals_eq_diagonal (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (wed_100 : v.BoundedFiltration (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R x) x ≤ 1 + 2 * ε := by
  have hc : Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) v = v := Mri_100.BoundedFiltration.truncate_normalized_eq (R := (R : ℝ≥0)) (by simpa using wed_100)
  have hlip : dist (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x) v ≤ dist x v := by
    have := (Mri_100.lipschitz_scaled_projection (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have h_loc_19368 : dist (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x) (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ 1 := by
    have := Mri_100.dist_discretization_le (L := M.Sub Unit) (θ := 0) one_pos (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [weighted_atlas_transform.filtration_eq_self_of_bounded] using this
  calc dist (weighted_atlas_transform.filtration_eq_self_of_bounded R x) x ≤ dist (weighted_atlas_transform.filtration_eq_self_of_bounded R x) (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x) + dist (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (Mri_100.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add h_loc_19368 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem two_mul_inv_cube_le_div_sq {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have adj_101 : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one adj_101]; linarith
  nlinarith

theorem exists_endpoint_growth_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
      ∃ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := large_scale_uniform_estimate hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J k ν hν hH σ' _ R hR₁ _ Z int_109 => ?_⟩
  have hz : ∀ u, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z))
      (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J (ν u) (hH u)).2.2.2.1 Z int_109
    refine dist_filtration_le_1 w.A.mass (v := σ' • y) (bounded_filtration_smul_1 hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => gal_200 (ν u)
            det := fun u => by simp [gal_200, Matrix.det_fin_two]
            exists_uniform_weight_relation := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [gal_200, eq_comm] using this
            z := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => weighted_atlas_transform.bounded_integral_filtration_of_element R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.FiltrationMatrices

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_matrix_family_exponent (hS : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
      ∃ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := FiltrationMatrices.exists_endpoint_growth_threshold hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J k ν hν hH σ' h1 R hR₁ hR₂ Z int_109
    => ?_⟩
  obtain ⟨D, hg, h_loc_13804, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J ν hν hH σ' h1 R hR₁ hR₂ Z int_109
  have hlo_102 := FiltrationMatrices.two_mul_inv_cube_le_div_sq sc.hundred_le_thirtieth_power σ'.coe_nonneg
  exact ⟨D, hg, h_loc_13804, fun u => (hd u).trans (by linarith)⟩

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
