module
public import P.TranslationScaleBound_M04227
public import P.EventuallySiegelFamilyEstimate_M90723

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

public theorem prime_field_condition : prime_matrix_condition_10 := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' h_loc_19683 hcol hc hη prime_measure_eq_3 h_irred l f e
  obtain ⟨δ, h_arg_4253, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.map_additive_coeffs.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.approximate_translations_of_small_range.injective p
  set W := algebraMap 𝒮.Base M.polynomial_ring_eq (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.polynomial_ring_eq := fun i => algebraMap 𝒮.Base M.polynomial_ring_eq (𝒮.frame f i) with hx
  set w := φ.map_additive_coeffs (M.approximate_translations_of_small_range.base W) ^ p with hw
  have h_mem_1416 : ∀ b, w * δ' b = φ.map_additive_coeffs ((M.univariate_coordinate_grading f).scaled_derivation_value_1 p M.approximate_translations_of_small_range.base δ b) +
      ∑ i, δ' (x i) * φ.map_additive_coeffs ((M.univariate_coordinate_grading f).scaled_derivation_value p M.approximate_translations_of_small_range.base i b) := fun b => by
    simpa using (prime_finite_type_condition p M.polynomial_ring_eq T 𝒮.Coord x W (M.univariate_coordinate_grading f) M.approximate_translations_of_small_range.base δ hδ).2.2.2.2 T'
      φ.map_additive_coeffs 1 δ' prime_measure_eq_3 b
  have hT := eventually_siegel_family_estimate p 𝒮.dim 𝒮.order 𝒮.trace_congruence_successor_bound 𝒮.AnalyticLocalSection M.polynomial_ring_eq M.Lift T M.Total M'.polynomial_ring_eq M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.approximate_translations_of_small_range M'.approximate_translations_of_small_range φ (fun i => i.elim (M.approximate_translations_of_small_range.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.univariate_coordinate_grading f).scaled_derivation_value_1 p M.approximate_translations_of_small_range.base δ) ((M.univariate_coordinate_grading f).scaled_derivation_value p M.approximate_translations_of_small_range.base))
    (fun i => i.elim (h_arg_4253 f) (ϖ f)) 1 δ' h_loc_19683 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) h_irred (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_mem_1416 b])
  choose z hz using hT
  have key : ∀ a, slice_intersection_dimension_bound M' l (φ.push (h_arg_4253 f a)) + ∑ i, δ' (x i) * slice_intersection_dimension_bound M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * slice_intersection_dimension_bound M' l (h_loc_19683 c) := by
    intro a
    have h := congrArg (filtered_piece_functional_1 M' l) (hz a)
    simp only [map_add, map_sum, map_smul, slice_dimension_eq, slice_bound_translation, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have h_loc_18213 : M.approximate_translations_of_small_range.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.base_eq_coord_red _
  have height_bihomogeneous_le : ∀ c, ∑ a, φ.matrix c a * φ.map_additive_coeffs (M.approximate_translations_of_small_range.base (η e a)) = s * M'.approximate_translations_of_small_range.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.map_additive_coeffs (P₀ l f e) + ∑ i, φ.map_additive_coeffs (P l f e i) * δ' (x i)
      = ∑ a, C * φ.map_additive_coeffs (M.approximate_translations_of_small_range.base (η e a)) ^ p *
          (slice_intersection_dimension_bound M' l (φ.push (h_arg_4253 f a)) + ∑ i, δ' (x i) * slice_intersection_dimension_bound M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, filtered_coordinate_map_1, map_sum, map_mul, map_pow, map_additive_coeffs_slice M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.map_additive_coeffs (M.approximate_translations_of_small_range.base (η e a))) ^ p * slice_intersection_dimension_bound M' l (h_loc_19683 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [height_bihomogeneous_le, mul_pow, filtered_coordinate_map_1, Finset.mul_sum, hw, h_loc_18213]
        exact Finset.sum_congr rfl fun _ _ => by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion
