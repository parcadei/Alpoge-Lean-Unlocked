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
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := exists_witt_coefficients_of_support_bound hg hx
  have wed_100 := R.specialization_compatible s _ g₀ h₀ _ _ (specializes_base_change (R.π i) hwx)
  rw [hρ, hπ] at wed_100
  refine specialization_mem_bounded_eval (hg' ▸ hg) (R.filtered_action_weight_bound hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) wed_100
  · exact hR ▸ uniform_test_bounds_transfer S hS (hy v a)
  · exact (hπ i x).symm ▸ complexity_bound_mono ((hy v a).1 i) (image_membership_criterion.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, scaled_pair_sum, hz, SpecialLinearAction.exists_compatible_valuation_family]
    convert mem_scaled_factorization_step S (projective_point_representative (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem finite_scale_estimate (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g₀) S.toSquareSummableGrading.coordinate_weight).step a ⊓ (D.exi_107.exi_113 (s, 1)).step a' ≤
      (D'.exi_107.exi_113 (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.toint_102.admissible_endomorphisms => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine le_of_test_set_subset fun y hy' => ?_
  have h₁ := complexity_bound_mono inf_le_left hy'
  rw [← factorization_smul, step_transform] at h₁
  obtain ⟨u, hu, rfl⟩ := image_membership_criterion.1 h₁
  have hu' : u ∈ bounded_aeval_of_common_denominator ((D.exi_107.exi_113 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := complexity_bound_mono ((exists_invariant_product_filtration D (S.ρ g₀⁻¹).1 fun v a => S.stabilizes_of_uniform_bounds (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (image_membership_criterion.2 ⟨_, complexity_bound_mono inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.binary_monomial_pushforward, weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] using this
  rw [← sum_projections_apply hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine complexity_bound_mono ((D'.exi_107.exi_113 (s, 1)).anti ?_) (odd_step_translation hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [step_le_of_projection_ne_zero hu h0, Int.le_ceil a']

theorem translated_fiber_decomposition :
    D'.exi_107.exi_113 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • exists_generic_factorization (S.ρ g₀) S.toSquareSummableGrading.coordinate_weight ⊞₂ D.exi_107.exi_113 (s, 1) := by
  refine (Mri_100.sum_eq_of_projection_add (finite_scale_estimate hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, projection_factorization, ← S.valuation_family_zero_eq_weight, D.projection_weight_eq_sum_1 hp, D'.projection_weight_eq_sum_1 hp, hz, point_action_eq_zero]

omit hc h₀ in
theorem projective_cross_difference_bound {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : is_analytic_evaluation n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = weighted_root_polynomial n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (to_homogeneous_elimination_data : f * y = f' * x) (s : K) :
    D'.exi_107.exi_113 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (rational_map_apply f f' s) ⊞₂ D.exi_107.exi_113 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := analytic_evaluation_uniqueness (injective_of_projective_separation hg) hG h h' hd
  have hcol : cont_diff_and_polynomial_of_linear_generators f * g 1 0 = cont_diff_and_polynomial_of_linear_generators f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, to_homogeneous_elimination_data]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := exists_upper_triangular_factor hf hcol s
  rw [translated_fiber_decomposition hS hg hg' hy hz hc h₀, S.coordinate_weight_eq_minor_valuation, f₀, f₁]; rfl

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
