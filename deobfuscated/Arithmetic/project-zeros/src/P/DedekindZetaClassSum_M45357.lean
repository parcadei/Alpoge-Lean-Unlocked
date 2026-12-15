import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.IdealCharacterSeriesExpansion_M72012
import P.CardCoordinateExtension_M64010
import P.TraceDualEqDual_M87026
import P.DirichletSeriesScaledIdeal_M91060
import P.ExistsDualIdealScalars_M85823

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma weighted_dirichlet_series_congr (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : weighted_dirichlet_series S W s = weighted_dirichlet_series S W' s := by
  unfold weighted_dirichlet_series
  congr 1
  funext x
  rw [h x x.2.1]

theorem dedekind_zeta_class_sum (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          weighted_dirichlet_series (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → weighted_dirichlet_series (curve_integrality_corollary (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          weighted_dirichlet_series (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_loc_2352
  have h_loc_13515 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have h_loc_4412 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    h_loc_4412 i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := exists_dual_ideal_scalars J h_loc_13515
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (h_loc_4412 i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (IdealCharacterData.tendsto_of_flat_valuation_transfer K).modulus := fun i ↦ by
      have h1 : (IdealCharacterData.tendsto_of_flat_valuation_transfer K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← IdealCharacterData.trivial_ideal_series_eq_dedekind_zeta (K := K) s, ideal_character_series_expansion (IdealCharacterData.tendsto_of_flat_valuation_transfer K) J h_loc_13515 hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine weighted_dirichlet_series_congr _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, ideal_character_coe]
    show principal_character_value (IdealCharacterData.tendsto_of_flat_valuation_transfer K) a / 1 * real_place_product ∅ (a : K) = 1
    rw [real_place_product_eq_one, div_one, mul_one, principal_character_value]
    by_cases ha : a = 0
    · simp [ha, IdealCharacterData.tendsto_of_flat_valuation_transfer]
    · simp [ha, IdealCharacterData.tendsto_of_flat_valuation_transfer, real_place_product_eq_one]
  · intro i s hs
    obtain ⟨α, hα, h_loc_16134⟩ := hσ i
    have eva_108 : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (h_loc_4412 i)
    have habs := abs_norm_dual _ eva_108
    rw [h_loc_16134, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [trace_dual_eq_dual _ eva_108, h_loc_16134, dirichlet_series_scaled_ideal α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have hlo_102 : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← hlo_102, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have tan_101 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg tan_101]
    exact Real.pi_pos.ne

end graded_family_bound_2

end Deduction_1
