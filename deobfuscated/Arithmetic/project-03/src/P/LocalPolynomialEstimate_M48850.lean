module
public import P.AbsoluteValuePartsLeOne_M22149
public import P.LogModulusLe_M07797
public import P.ExistsRadiusOfNormalizedScaling_M42319

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω ψ φ : Type}

theorem LocalHeightFamily.local_polynomial_estimate_2 [Finite ψ] [Finite φ] (h_loc_22416 : padic_number_field_polynomial_condition) (hs : s.SeparatedBasisData)
    (V : LocalHeightFamily hT s d Ω) (c : PivotPairData s ψ φ) (hp : c.power = s.weighted_basis_size)
    (hc : ∀ i, c.lines i = LocalPolynomialData.support_index_locus (c.index_sets i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).PlaceAssignment c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.fiber_series_compatibility hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, h_le_1312, H⟩ := WeightedBranchData.exists_radius_of_normalized_scaling (F := fun o => (V.X o).F) (J := V.J) h_loc_22416 hT
    (fun o => (V.X o).finrank_eq) V.one_le_log_norm_discr_sum c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.weighted_basis_size_1) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_lt_1269 : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos h_le_1312 h_lt_1269, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have blo_104 : 1 ≤ V.J o := V.one_le_log_norm_discr_sum o
  have hsize : 1 ≤ (V.X o).size := (V.X o).one_le_prod_max_abs_1
  have h_loc_7538 : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self h_le_1312.le hM1
  have exh_100 : Real.log s.weighted_basis_size_1 ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.weighted_basis_size_1 ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have h_loc_13705 := H o (fun v => .inr ((F o).place_witness_eq v)) (fun w => (F o).index_map_eq_1 w.maximalIdeal)
    (((V.X o).number_field_log_bound_le_size.trans hlt).trans h_loc_7538)
    (fun w z hz => by
      have := hm.finite_place_generator_le_one (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.infinite_place_generator_bound (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr exh_100)))
  rw [hm.place_sum_eq_log_difference (F o)] at h_loc_13705
  have h_loc_4271 := (F o).local_exponent_sum_sub_correction
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end w_arith.scalar_extension_condition_1
