import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.PeriodicIdealThetaEstimate_M21366
import P.SpecializationEqThetaTsum_M64632
import P.LogPlaceCoordinateOfNe_M47694
import P.RealPlaceProductMulSelf_M67164

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma log_place_product_identity (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (log_place_coordinate_1 y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * log_place_coordinate y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * log_place_coordinate y v.1)⁻¹) =
      t ^ real_place_weight K A * ∏ v ∈ A, Real.exp (log_place_coordinate_1 (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * log_place_coordinate y v = Real.exp (log_place_coordinate_1 y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, log_place_coordinate]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, log_place_coordinate_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (log_place_coordinate_1 y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (log_place_coordinate_1 y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * log_place_coordinate_1 y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * log_place_coordinate_1 y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [sum_mul_log_place_eq_zero, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(log_place_coordinate_1 y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, log_place_coordinate_1 y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -log_place_coordinate_1 y v.1 / 2 = -(∑ v ∈ A, log_place_coordinate_1 y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, real_place_weight]
  ring

private lemma periodic_ideal_sum_estimate (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_le_1348 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    split_index_polynomial A y * exists_aeval_compatible_specialization (Λ : Set K) w A (fun v ↦ 1 / t * log_place_coordinate y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ real_place_weight K A : ℝ) : ℂ)) *
        (split_index_polynomial A (-y) * exists_aeval_compatible_specialization (curve_integrality_corollary (M : Set K))
          (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * log_place_coordinate (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * log_place_coordinate y v := fun v ↦ by unfold log_place_coordinate; positivity
  have hinv : (fun v ↦ (1 / t * log_place_coordinate y v)⁻¹) = fun v ↦ t * log_place_coordinate (-y) v := by
    funext v
    simp only [log_place_coordinate, log_place_coordinate_neg, Real.exp_neg]
    field_simp
  rw [periodic_ideal_theta_estimate Λ M hΛ hM h_le_1348 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (log_place_product_identity A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold split_index_polynomial
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * exists_aeval_compatible_specialization (curve_integrality_corollary (M : Set K))
          (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * log_place_coordinate (-y) v)) * hs

theorem periodic_ideal_theta_measure_bound (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_1348 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    weighted_archimedean_sum (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ real_place_weight K A : ℝ) : ℂ)) *
        weighted_archimedean_sum (curve_integrality_corollary (M : Set K)) (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, h_loc_11489⟩ := exists_transformed_fractional_ideal M hM
  set ŵ := weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with h_arg_7283
  have h_loc_11524 : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ lattice_unit_weight_estimate Λ M hM h_le_1348 A w hper hunit ε a (by rw [← h_loc_11489]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    split_index_polynomial A y * exists_aeval_compatible_specialization (curve_integrality_corollary (M : Set K)) ŵ A (fun v ↦ t * log_place_coordinate y v) with hh
  have h_loc_5859 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← h_loc_11489]
    exact weighted_unit_translation M' ŵ A h_loc_11524 t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (log_space_region K)
      (volume : Measure (logSpace K)) := by
    unfold log_space_region
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' log_space_region K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : weighted_archimedean_sum (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ real_place_weight K A : ℝ) : ℂ)) *
        ∫ y in log_space_region K, h (-y) := by
    unfold weighted_archimedean_sum
    rw [← integral_const_mul]
    congr 1
    funext y
    exact periodic_ideal_sum_estimate Λ M hΛ hM h_le_1348 A w B hper hw t ht y
  have hneg : ∫ y in log_space_region K, h (-y) = ∫ y in Neg.neg ⁻¹' log_space_region K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (log_space_region K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' log_space_region K, h y = ∫ y in log_space_region K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact h_loc_5859 x ε
  rw [key, hneg, hfd]
  rfl

end graded_family_bound_2

end Deduction_1
