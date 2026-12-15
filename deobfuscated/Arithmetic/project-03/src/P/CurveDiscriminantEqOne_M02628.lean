import P.PadicRowComparison_M17601

noncomputable section

namespace w_arith.AbelianHeights_1.Dual

open AlgebraicGeometry NumberField Neron_1 int_106 PairedCoreHypotheses is_dependent_over_set

namespace weierstrass_point_condition_1

def finite_cardinality_bound : Alg_100 := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : Alg_100) (by norm_num : 0 < 3))

theorem weierstrass_constant_cube : finite_cardinality_bound ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : Alg_100) (by norm_num : 0 < 3))

abbrev curve_coordinate_algebra : Equ_100 := IntermediateField.adjoin ℚ {finite_cardinality_bound}

instance : NumberField curve_coordinate_algebra where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic finite_cardinality_bound).isIntegral

def tangent_minor_polynomial : curve_coordinate_algebra := ⟨finite_cardinality_bound, IntermediateField.mem_adjoin_simple_self ℚ finite_cardinality_bound⟩

theorem tangent_minor_cube : tangent_minor_polynomial ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact weierstrass_constant_cube.trans (map_ofNat (algebraMap curve_coordinate_algebra Alg_100) 28).symm

def integral_curve_coordinate : 𝓞 curve_coordinate_algebra :=
  ⟨tangent_minor_polynomial, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [tangent_minor_cube]
    have h_loc_20446 := (28 : 𝓞 curve_coordinate_algebra).isIntegral_coe
    rwa [map_ofNat] at h_loc_20446⟩

theorem integral_constant_cube : integral_curve_coordinate ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact tangent_minor_cube

def integral_projective_curve : WeierstrassCurve.Projective (𝓞 curve_coordinate_algebra) := ⟨integral_curve_coordinate, 0, 1, 0, 0⟩

theorem curve_discriminant_eq_one : integral_projective_curve.Δ = 1 := by
  have h := integral_constant_cube
  simp only [integral_projective_curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def coordinate_projective_curve : WeierstrassCurve.Projective curve_coordinate_algebra :=
  integral_projective_curve.map (algebraMap (𝓞 curve_coordinate_algebra) curve_coordinate_algebra)

instance : coordinate_projective_curve.IsElliptic :=
  ⟨by rw [coordinate_projective_curve, WeierstrassCurve.map_Δ, curve_discriminant_eq_one, map_one]; exact isUnit_one⟩

end weierstrass_point_condition_1

open weierstrass_point_condition_1 in
theorem weierstrass_point_property : weierstrass_point_condition_1 := by
  intro hUp h_loc_15176 h_loc_2020 h_loc_3244 h_arg_9782 h_loc_15878 h_arg_12706 g
  obtain ⟨E, c, hdim, hc⟩ := h_arg_9782 h_loc_2020 h_loc_3244 curve_coordinate_algebra coordinate_projective_curve
  have hE : abelian_variety_condition_2 (⟨E.X, E.grp, E.proper, E.integral⟩ : AbelianVariety_1 curve_coordinate_algebra) :=
    h_arg_12706 h_loc_15878 curve_coordinate_algebra integral_projective_curve E c (by rw [curve_discriminant_eq_one]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : AbelianVariety_1 curve_coordinate_algebra, B.dim = n ∧ abelian_variety_condition_2 B := by
    induction n with
    | zero => exact (h_loc_15176 curve_coordinate_algebra).1
    | succ n ih =>
      obtain ⟨B, hB, weight_le⟩ := ih
      obtain ⟨C, hC, mem_of_coeff_mem⟩ := (h_loc_15176 curve_coordinate_algebra).2 B _ weight_le hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), mem_of_coeff_mem⟩
  obtain ⟨A, hA, h_measurable_7⟩ := key g
  refine ⟨curve_coordinate_algebra, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, h_arg_9084⟩ := hUp curve_coordinate_algebra L a A h_measurable_7
  exact ⟨A', ψ, 𝒩, hψ, h_arg_9084⟩

end w_arith.AbelianHeights_1.Dual
