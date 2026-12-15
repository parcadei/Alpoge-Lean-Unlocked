import P.ModelLiftingPrinciples_M83199
import P.MapLaurentSeriesAlgebraMap_M29472
import P.LeadingCoeffSumNeZero_M86060
import P.AevalReindexedSumVariables_M85998
import P.AevalScaledAlgebraMapOfHomogeneous_M62440

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1 Genus_1.OppositeUnipotentFactorization NumberFieldPolynomialEval AbsoluteValueSum PolynomialProjection NumberFieldPolynomialMap_1

private theorem power_series_map_id {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem laurent_condition_of_order_leading_coeff {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : laurent_series_condition k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem discriminant_of_polynomial_data : polynomial_discriminant_criterion := by
  intro cells discriminant_identity_1 position discriminant_index_eq discriminant_identity finite_index_bound_5 iterated_derivative_bound_of_abelian_condition δ Δ hδ hΔ F _ _ G x hG eval2_smul_of_is_homogeneous hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, h_diff_62, hreg⟩ :=
    exists_chart_series_of_smooth_point discriminant_identity_1 position G x hG eval2_smul_of_is_homogeneous hx hx0
  have h_loc_16456 : exists_lift_of_reduction X = exists_lift_of_reduction X₀ := by
    simpa only [power_series_map_id] using (hreg F (RingHom.id F)).1
  have hA : laurent_genus_condition (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X) := by
    rw [h_loc_16456]
    exact chart_series_consequence cells discriminant_identity_1 discriminant_index_eq discriminant_identity finite_index_bound_5 hδ hpos
  have hg : 0 < prime_matrix_condition_of_siegel_geometry δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha h_arg_11520 => exists_fixed_pair_decomposition discriminant_identity_1 position iterated_derivative_bound_of_abelian_condition
    (fun h => exists_normalized_gap_basis discriminant_identity_1 discriminant_index_eq discriminant_identity h) hδ hΔ hG eval2_smul_of_is_homogeneous hx hx0 hX w a hw ha h_arg_11520, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, h_loc_14091, hCe, h_loc_1261⟩ := (cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence F (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, h_arg_6944⟩ := block_normal_form_estimate cells C h_loc_14091 hCe h_loc_1261 v ι μ hι
  set h_loc_1579 : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have h_loc_13258 : etale_chart_series_condition (map φ G) (φ ∘ x) h_loc_1579 (ρ.map φ) := ((discriminant_identity_1 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨h_arg_9062, ρ', h_lt_442, h_loc_17569⟩ := ((discriminant_identity_1 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) h_loc_1579 (ρ.map φ) h_loc_13258).2.2.1 μ' Φ hΦ
  obtain ⟨D, h_loc_17076, -, h_loc_9630⟩ := exists_normalized_gap_basis discriminant_identity_1 discriminant_index_eq discriminant_identity hpos
  have hDF : D.ring = exists_lift_of_reduction X₀ := by
    have h_loc_9710 : D.map (RingHom.id F) = D := by
      cases D
      simp only [FixedPairDecomposition.map, power_series_map_id]
    simpa only [h_loc_9710, power_series_map_id] using h_loc_9630 F (RingHom.id F)
  have h_loc_25057 : exists_lift_of_reduction h_loc_1579 = exists_lift_of_reduction (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = exists_lift_of_reduction h_loc_1579 := by rw [h_loc_25057, h_loc_9630 E φ]
  have hmem : ∀ f ∈ exists_lift_of_reduction X, f.map φ ∈ exists_lift_of_reduction h_loc_1579 := by
    intro f hf
    rw [← hDE]
    exact ((cells.specializes_to_endomorphism_polynomial.core_identity_2 F (prime_matrix_condition_of_siegel_geometry δ) D h_loc_17076).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← h_loc_16456])
  have hlo_136 : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ exists_lift_of_reduction (Φ ∘ h_loc_1579) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [h_arg_6944 f, ← h_arg_9062]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact smul_mem_subalgebra _ a h
  have hk : ∀ k ∈ Set.Icc (2 * prime_matrix_condition_of_siegel_geometry δ) (4 * prime_matrix_condition_of_siegel_geometry δ), ∃ y ∈ exists_lift_of_reduction (Φ ∘ h_loc_1579), laurent_series_condition k y ∧
      BoundedFiltration {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, wed_100⟩ := hι.2.2 k hk
    exact ⟨y, hlo_136 y hy, laurent_condition_of_order_leading_coeff ho hl, wed_100⟩
  obtain ⟨y, hyr, h_loc_22616, hyv⟩ := hk (2 * prime_matrix_condition_of_siegel_geometry δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, h_le_1494, bounded_specialize_integer_variables⟩ := hk (2 * prime_matrix_condition_of_siegel_geometry δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', h_loc_10454, -, h_arg_13088⟩ := (cells.finite_integer_condition_3 E (prime_matrix_condition_of_siegel_geometry δ) (D.map φ)
    μ' (((cells.specializes_to_endomorphism_polynomial.core_identity_2 F (prime_matrix_condition_of_siegel_geometry δ) D h_loc_17076).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have h_subset_37 : C'.ring = exists_lift_of_reduction (Φ ∘ h_loc_1579) := by rw [← h_arg_13088.2, hDE, h_arg_9062]
  have h_loc_13811 := chart_series_map discriminant_identity_1 hpos φ
  obtain ⟨c, hc0, hc⟩ := (discriminant_identity δ E _ _ h_loc_13811).2
  have h_subset_83 : ∀ j, Φ c * (Φ ∘ h_loc_1579) j ∈ exists_lift_of_reduction (Φ ∘ h_loc_1579) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← h_loc_25057] at h₁
    rw [Function.comp_apply, ← map_mul, ← h_arg_9062]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have h_loc_1640 : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have h_ne_zero_122 : ∑ i, φ (l i) • (Φ ∘ h_loc_1579) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • h_loc_1579 i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ h_loc_1579) i = Φ (∑ i, φ (l i) • h_loc_1579 i) := by
      simp only [Function.comp_apply, map_sum, series_equiv_map_smul]
    rw [h₂, h₁]
    intro h
    apply h_diff_62
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', h_arg_11648, hH, h_le_7456, eva_108, heq⟩ := normalized_gap_basis_linear_form cells hg h_lt_442 C'
    h_loc_10454 h_subset_37 (fun i => φ (l i)) h_loc_1640 h_ne_zero_122 (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) h_subset_83 y z hyr hzr h_loc_22616 h_le_1494
  refine ⟨Φ ∘ h_loc_1579, ρ', c', y, z, n, H, H', h_lt_442, ?_, h_loc_22616, h_le_1494, hyv, bounded_specialize_integer_variables, hc', h_arg_11648, hH, h_le_7456, eva_108, heq⟩
  rw [h_loc_17569, hμ']
  rfl

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
