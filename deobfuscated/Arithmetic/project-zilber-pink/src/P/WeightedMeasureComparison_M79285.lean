module
public import P.PrimeCountingScaleBound_M91272
public import P.GaloisProfileBaseChangeBound_M70160
public import P.BaseChangeCompatibility_M95510
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsWeightApproximation_M98102

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PrimePlaceMeasure

open Classical in
theorem weighted_measure_comparison (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (h_le_1176 : 7 ≤ (P : ℕ)) {l : ℝ} (exc_100 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_loc_6669 : Measurable U) (dedekind_valuation : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_loc_17662 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_loc_11649 : ∀ e₁ e₂ : characteristic_locus → ZMod (P : ℕ), siegel_uniformization_1 (exi_114 e₁ e₂) →
      int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.dist_le_of_rare_residue_error P (y v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - polynomial_bound_by_sixth_power v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {combine_invariant_families : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, matrix_pair_value (w.ι P hP) ((PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L)) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) →
      ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
      (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : prime_field_alg_closure P) →
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
        dist (w.dist_le_of_rare_residue_error P combine_invariant_families) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.dist_le_of_rare_residue_error P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average|) :
    dist (w.dist_le_of_rare_residue_error P (l⁻¹.toNNReal • combine_invariant_families))
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence f) (fun (_ : Unit) => profile_sequence g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo_200 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_loc_10909 : ∀ x : ZMod ((P : ℕ) ^ 1), admissible_ray_of_local_bounds (P : ℕ) 0 x = χ x := by
    intro x
    rw [admissible_ray_zero_eq_cast (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : characteristic_locus → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : characteristic_locus → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_loc_7251 : siegel_uniformization_1 (exi_114 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (uniform_fibers_of_equiv g)
  have h_loc_17868 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_loc_10909]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_loc_17930 : ∀ ω, admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_loc_10909]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, admissible_ray_of_local_bounds (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_loc_10909]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_loc_25247 : ∀ c : ZMod ((P : ℕ) ^ 1), siegel_uniformization_1 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := PrimeDistribution_10.uniform_add_mul hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, polynomial_bound_by_sixth_power v ≤ 6 := by
    intro v; fin_cases v <;> simp [polynomial_bound_by_sixth_power]
  have h_cont_63 : ∀ v : Fin 3, w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (fun (_ : Unit) => profile_sequence U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - polynomial_bound_by_sixth_power v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U (fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [com_125.FlatUltrafilterModel.cone_unit_eq, com_125.FlatUltrafilterModel.cone_eq_indicator_transform w.exists_derivation_over_algebraic_extension h_le_1176 h_loc_6669 ⟨1, dedekind_valuation⟩ (h_loc_25247 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_loc_17868 _ (hn3 v) ω
  have h_le_1930 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_loc_17662 μ
  have h_le_8637 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P 1 (Sum.elim (fun (_ : Unit) => profile_sequence f) (fun (_ : Unit) => profile_sequence g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [com_125.FlatUltrafilterModel.two_component_family_eq_cone_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [com_125.FlatUltrafilterModel.cone_eq_indicator_transform w.exists_derivation_over_algebraic_extension h_le_1176 hfm ⟨3, h_le_1930⟩ (siegel_uniformization_1.exists_level_three_translate hE),
      com_125.FlatUltrafilterModel.cone_eq_indicator_transform w.exists_derivation_over_algebraic_extension h_le_1176 hgm ⟨3, h_le_8637⟩ (h_loc_25247 4)]
    have h_loc_21023 : (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_loc_17930
    have nor_101 : (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_loc_21023, nor_101]
  set nd : Fin 3 → OnePoint (prime_field_alg_closure P) := fun v => ((((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with hnd
  set scaled_pair_sum : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P U fun ω => e₁ ω + ((polynomial_bound_by_sixth_power v : ℕ) : ZMod (P : ℕ)) * e₂ ω with outside_exceptional_primes
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (int_cast_injective_of_seven_le h_le_1176)
  set z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun x => scaled_pair_sum (Function.invFun nd x) with h_arg_1171
  have bounded_specialize_integer_variables : ∀ v, z (nd v) = scaled_pair_sum v := by
    intro v
    show scaled_pair_sum (Function.invFun nd (nd v)) = scaled_pair_sum v
    rw [Function.leftInverse_invFun hinj v]
  have height_bihomogeneous_le : ∀ v, matrix_pair_value (w.ι P hP) ((PrimeDistribution_10.integer_matrix (polynomial_bound_by_sixth_power v)).map (Int.cast : ℤ → 𝓞 L)) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [matrix_pair_value, PrimeDistribution_10.integer_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate, hnd, Matrix.map_apply]
  have h_loc_13763 : (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) ∉ Set.range nd := by
    rintro ⟨v, wed_100⟩
    have h1 : (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) = ((6 : ℤ) : prime_field_alg_closure P) := OnePoint.coe_injective wed_100
    have h3 : (((6 - ((polynomial_bound_by_sixth_power v : ℕ) : ℤ)) : ℤ) : prime_field_alg_closure P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)] at h3
    have h_le_6051 : polynomial_bound_by_sixth_power v ≤ 3 := by fin_cases v <;> simp [polynomial_bound_by_sixth_power]
    have hpos : (0 : ℤ) < 6 - ((polynomial_bound_by_sixth_power v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_le_1176
    omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (weighted_atlas_transform.field_range_le_of_ratios_generate (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : prime_field_alg_closure P) =
      (weighted_atlas_transform.field_range_le_of_ratios_generate (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : prime_field_alg_closure P) := by
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_ne_zero_193 := hF nd hinj height_bihomogeneous_le _ h_loc_13763 exists_ad_nilpotent_eigenvector_of_row_pairings z
  have hinf : finite_point_modification (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, PrimeDistribution_10.finite_point_modification_of_agreement P scaled_pair_sum z bounded_specialize_integer_variables]
    exact h_loc_11649 e₁ e₂ h_loc_7251
  rw [hinf] at h_ne_zero_193
  have hsum : ∑ v, dist (w.dist_le_of_rare_residue_error P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [bounded_specialize_integer_variables]
    simp only [outside_exceptional_primes]
    rw [← h_cont_63 v, w.residue_algebra_map_mul]
    erw [MetricCone.dist_smul_smul]
    rw [Real.coe_toNNReal _ hlo_200.le]
    exact mul_le_mul_of_nonneg_left (hy v) hlo_200.le
  have h_loc_21451 : ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [bounded_specialize_integer_variables]
    simp only [outside_exceptional_primes]
    rw [← h_cont_63 v]
    erw [Mri_100.residue_weight_eq_succ]
    erw [w.exists_derivation_over_algebraic_extension.projection_coloring_eq_zero_1 P h_le_1176 (fun _ => profile_sequence_bound h_loc_6669 ⟨1, dedekind_valuation⟩) (PrimeDistribution_10.uniform_single_coordinate (h_loc_25247 _)), mul_zero]
  rw [h_loc_21451, abs_zero, add_zero] at h_ne_zero_193
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr hlo_200.le), inv_mul_cancel₀ hlo_200.ne', Real.toNNReal_one]
  have hlo_120 : w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hlo_120, w.residue_algebra_map_mul]
  erw [MetricCone.dist_smul_smul]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ hlo_200.le]
  have key : dist (w.dist_le_of_rare_residue_error P combine_invariant_families) (l.toNNReal • (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have abv_100 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.dist_le_of_rare_residue_error P combine_invariant_families) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hlo_200.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end PrimePlaceMeasure

end com_125.Field.Quantitative_1
