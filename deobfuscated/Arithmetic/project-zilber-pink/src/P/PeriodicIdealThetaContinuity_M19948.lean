import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.PeriodicIdealThetaMeasureBound_M87284
import P.ContinuousOnWeightedTheta_M81346
import P.RealPlaceProductMulSelf_M67164

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem periodic_ideal_theta_continuity (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_1348 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = weighted_archimedean_sum (Λ : Set K) w A ∧
      P.g = weighted_archimedean_sum (curve_integrality_corollary (M : Set K)) (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = real_place_weight K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = real_place_factor_1 K w A ∧ P.g₀ = real_place_factor_1 K (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', h_ne_zero_979, hM'⟩ := exists_transformed_fractional_ideal M hM
  have h_loc_3852 : ∀ b, ‖weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := weighted_lattice_norm_le Λ M w B hw
  have h_loc_23204 := continuous_on_weighted_theta Λ hΛ w B hw A
  have h_cont_123 : ContinuousOn (weighted_archimedean_sum (curve_integrality_corollary (M : Set K))
      (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact continuous_on_weighted_theta M' h_ne_zero_979 _ B h_loc_3852 A
  have h_mem_1416 : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ weighted_archimedean_sum (S : Set K) u A t - real_place_factor_1 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := theta_limit_error_le S hS u B hu A
    have h1 : (fun t : ℝ ↦ weighted_archimedean_sum (S : Set K) u A t - real_place_factor_1 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < real_place_weight K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold real_place_weight
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := weighted_archimedean_sum (Λ : Set K) w A
            g := weighted_archimedean_sum (curve_integrality_corollary (M : Set K)) (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := real_place_weight K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := real_place_factor_1 K w A
            g₀ := real_place_factor_1 K (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := h_loc_23204.locallyIntegrableOn measurableSet_Ioi
            hg_int := h_cont_123.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact periodic_ideal_theta_measure_bound Λ M hΛ hM h_le_1348 A w B hper hw hunit x hx
            hf_top := h_mem_1416 Λ hΛ w hw
            hg_top := fun r ↦ by
              have := h_mem_1416 M' h_ne_zero_979 _ h_loc_3852 r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end graded_family_bound_2

end Deduction_1
