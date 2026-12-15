import Mathlib
import P.LatticeMulShiftBound_M82281
import P.ValuationNegNatMono_M49813
import P.AdicUnitFiltration_M05699
import P.OneMatrixAction_M43182

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem local_subgroup_eventually_le_norm_group (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → adic_unit_filtration K v k ≤ local_norm_subgroup K M v := by
  classical
  obtain ⟨d, has_matrix_derivative_at_ratio, h_loc_4460⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have h_loc_1026 : (d : K) ≠ 0 := Int.cast_ne_zero.mpr has_matrix_derivative_at_ratio
  have coefficient_linear_map_3 : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) h_loc_1026)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) h_loc_1026 • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := exists_lattice_mul_shift (v := v) (d • α₀) coefficient_linear_map_3 h_loc_4460
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [adic_unit_filtration, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have h_loc_3002 : (U : F ⊗[K] M) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := independent_image_criterion (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact lattice_norm_antitone (d • α₀) (by omega) hs
  have hfix : arithmeticAction_1 K M F σ U = U := by
    rw [hUc]; exact arithmetic_action_map_1 σ _
  obtain ⟨w, -, hw⟩ := (lattice_mul_shift_bound (d • α₀) coefficient_linear_map_3 c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U h_loc_3002 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
