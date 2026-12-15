module

public import P.ValuationEqExpNegValuationExponent_M83111
public import P.ExistsWittCoefficientsOfSupportBound_M76080
public import P.ExistsUpperTriangularFactor_M19157
import P.InfStepLeSumStep_M77897
import P.FiltrationSumProjection_M65838

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
open weighted_atlas_transform MetricCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : Fin_101.{0} K} {m k : ℕ} {S : SpecialLinearAction M} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m)
  {D D' : Data_1 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = projective_point_matrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.UniformTestBounds ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : PrescribedLocalFactors b (fun v => projective_point_representative (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, local_vojta_condition (s : OnePoint K) ((g * (diagonal_unit t * elementary_sl_matrix β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonal_unit t * elementary_sl_matrix β)) i j))
include hS hg hg' hy hz hc h₀

theorem odd_step_translation {c : ℤ} {x : M.W} (hx : x ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ bounded_aeval_of_common_denominator ((D'.exi_107.exi_113 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := differential_cover_transform S hS
  obtain ⟨w, hw, wed_100⟩ := exists_witt_coefficients_of_support_bound hg hx
  have hv' := R.specialization_compatible s _ g₀ h₀ _ _ (specializes_base_change (R.π i) wed_100)
  have hw' := R.filtered_action_weight_bound (z' := scaled_pair_sum D') hc (fun v a => hR ▸ uniform_test_bounds_transfer S hS (hy v a))
    (fun v a j => hR ▸ stab_iff_maps_to.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := specialization_mem_bounded_eval (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, scaled_pair_sum, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact mem_scaled_factorization_step S (projective_point_representative (l v)) (n v) (hy v a) j hu

theorem finite_scale_estimate (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g₀) S.toSquareSummableGrading.coordinate_weight).step a ⊓ (D.exi_107.exi_113 (s, 1)).step a' ≤
    (D'.exi_107.exi_113 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine le_of_test_set_subset fun x ⟨hx, hx'⟩ => ?_
  rw [← factorization_smul, step_transform] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := image_membership_criterion.1 hx
  have back : x₀ ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stab_iff_maps_to.1 ((exists_invariant_product_filtration D (S.ρ g₀⁻¹).1 fun v a => S.stabilizes_of_uniform_bounds (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.integral_filtration_at_infty hp).1]
  rw [← sum_projections_apply hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine complexity_bound_mono ((D'.exi_107.exi_113 (s, 1)).anti ?_) (odd_step_translation hS hg hg' hy hz hc h₀ back i)
    have := step_le_of_projection_ne_zero hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem translated_fiber_decomposition : D'.exi_107.exi_113 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g₀) S.toSquareSummableGrading.coordinate_weight ⊞₂ D.exi_107.exi_113 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (Mri_100.sum_eq_of_projection_add (finite_scale_estimate hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.projection_weight_eq_sum_1 hp, D.projection_weight_eq_sum_1 hp, hz, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, S.coordinate_weight_eq_minor_valuation, point_action_eq_zero, mul_zero, zero_add]

omit hc h₀ in
theorem projective_cross_difference_bound {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = weighted_root_polynomial n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (to_homogeneous_elimination_data : f * y = f' * x) (s : K) :
    D'.exi_107.exi_113 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (rational_map_apply f f' s) ⊞₂ D.exi_107.exi_113 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := analytic_evaluation_uniqueness (injective_of_projective_separation hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := exists_upper_triangular_factor (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, to_homogeneous_elimination_data]) s
  rw [translated_fiber_decomposition hS hg hg' hy hz hc h₀, S.coordinate_weight_eq_minor_valuation, v₀, v₁]
  rfl

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
