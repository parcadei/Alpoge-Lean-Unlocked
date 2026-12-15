import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.NormSubOneMemOfMap_M02300
import P.NormSubOneMem_M31908
import P.PositiveOfFiniteInvariant_M87460

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem complex_extension_ideal_bound {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) (analytic_condition_on_extension : Ideal (𝓞 E)) (h_loc_17229 : analytic_condition_on_extension ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (a : 𝓞 E) (ha : ideal_element_condition_3 E L' analytic_condition_on_extension a) :
    ideal_element_condition_3 K L m (Algebra.intNorm (𝓞 K) (𝓞 E) a) := by
  obtain ⟨ha0, harnack_imaginary_part, h_lt_942⟩ := ha
  refine ⟨Algebra.intNorm_ne_zero.mpr ha0, norm_sub_one_mem m (h_loc_17229 harnack_imaginary_part), ?_⟩
  intro v _
  have hx : ((a : E)) ≠ 0 := by
    intro h0
    exact ha0 (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E) := by
    intro w hw
    obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := E) (K := L') w
    refine h_lt_942 ⟨w, hw⟩ ?_
    simp only [real_places_1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w', hw', hcx w'⟩
  have key := real_place_positivity hx hpos v.1 v.2
  have hc : ((Algebra.intNorm (𝓞 K) (𝓞 E) a : 𝓞 K) : K) = Algebra.norm K (a : E) :=
    Algebra.algebraMap_intNorm (K := K) (L := E) a
  rw [hc]
  exact key

private theorem tower_extension_ideal_bound {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] (m : Ideal (𝓞 K)) (analytic_condition_on_extension : Ideal (𝓞 E))
    (h_loc_17229 : analytic_condition_on_extension ≤ m.map (algebraMap (𝓞 K) (𝓞 E))) (A : Ideal (𝓞 L'))
    (hA : IsCoprime A (analytic_condition_on_extension.map (algebraMap (𝓞 E) (𝓞 L')))) :
    IsCoprime (Ideal.relNorm (𝓞 L) A) (m.map (algebraMap (𝓞 K) (𝓞 L))) := by
  have hle : analytic_condition_on_extension.map (algebraMap (𝓞 E) (𝓞 L')) ≤ m.map (algebraMap (𝓞 K) (𝓞 L')) := by
    calc analytic_condition_on_extension.map (algebraMap (𝓞 E) (𝓞 L'))
        ≤ (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L')) := Ideal.map_mono h_loc_17229
      _ = m.map (algebraMap (𝓞 K) (𝓞 L')) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have h_loc_22077 : m.map (algebraMap (𝓞 K) (𝓞 L')) =
      (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hA' : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L'))) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hA ⊢
    exact eq_top_iff.mpr (hA.symm.le.trans (sup_le_sup_left hle A))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA'
  have hx1 : x - 1 ∈ (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [← h_loc_22077]
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have hN := norm_sub_one_mem (m.map (algebraMap (𝓞 K) (𝓞 L))) hx1
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨Algebra.intNorm (𝓞 L) (𝓞 L') x, Ideal.intNorm_mem_spanNorm (𝓞 L) hx,
      1 - Algebra.intNorm (𝓞 L) (𝓞 L') x, ?_, by ring⟩
  have := neg_mem hN
  rwa [neg_sub] at this

theorem algebra_tower_extension {K E L L' : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E] [Algebra E L']
    [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois E L'] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) {analytic_condition_on_extension : Ideal (𝓞 E)} (h_loc_17229 : analytic_condition_on_extension ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    {I J : Ideal (𝓞 E)} (h : ideal_congruent E L' analytic_condition_on_extension I J) :
    ideal_congruent K L m (Ideal.relNorm (𝓞 K) I) (Ideal.relNorm (𝓞 K) J) := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_loc_13737, hBc, heq⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) a, Algebra.intNorm (𝓞 K) (𝓞 E) b,
    Ideal.relNorm (𝓞 L) A, Ideal.relNorm (𝓞 L) B,
    complex_extension_ideal_bound hcx m analytic_condition_on_extension h_loc_17229 a ha, complex_extension_ideal_bound hcx m analytic_condition_on_extension h_loc_17229 b hb,
    (Ideal.relNorm_eq_bot_iff).not.mpr hA, (Ideal.relNorm_eq_bot_iff).not.mpr hB,
    tower_extension_ideal_bound m analytic_condition_on_extension h_loc_17229 A h_loc_13737, tower_extension_ideal_bound m analytic_condition_on_extension h_loc_17229 B hBc, ?_⟩
  have h2 := congrArg (Ideal.relNorm (𝓞 K)) heq
  simp only [map_mul, Ideal.relNorm_singleton] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) B] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) B]
  exact h2

end

end two_operator_vanishing_principle

end Deduction_1
