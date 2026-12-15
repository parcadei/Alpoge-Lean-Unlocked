import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.NormSubOneMem_M31908
import P.PositiveOfFiniteInvariant_M87460

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_ideal_character_extension {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (hK' : ∀ w : InfinitePlace K', w.IsComplex) (c : IdealCharacterData K) :
    ∃ e : IdealCharacterData K', e.modulus = c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) ∧
      ∀ I : Ideal (𝓞 K'), e.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) := RingOfIntegers.algebraMap.injective K K'
  have hcop : ∀ I : Ideal (𝓞 K'), IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus ↔
      IsCoprime I (c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))) := by
    intro I
    rw [Ideal.isCoprime_iff_exists, Ideal.isCoprime_iff_exists]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨algebraMap (𝓞 K) (𝓞 K') x, Ideal.relNorm_le_comap (𝓞 K) I hx,
        algebraMap (𝓞 K) (𝓞 K') y, Ideal.mem_map_of_mem _ hy, ?_⟩
      rw [← map_add, hxy, map_one]
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, by ring⟩
      · rw [← Ideal.spanNorm_eq]
        exact Ideal.intNorm_mem_spanNorm (𝓞 K) hx
      · have h1 : x - 1 ∈ c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) := by
          have : x - 1 = -y := by rw [← hxy]; ring
          rw [this]
          exact Submodule.neg_mem _ hy
        have h2 := Deduction_1.two_operator_vanishing_principle.norm_sub_one_mem c.modulus h1
        have : 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x = -(Algebra.intNorm (𝓞 K) (𝓞 K') x - 1) := by ring
        rw [this]
        exact Submodule.neg_mem _ h2
  refine ⟨{
    toFun := fun I => c.toFun (Ideal.relNorm (𝓞 K) I)
    modulus := c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))
    real_places := ∅
    modulus_ne_bot := by
      intro h
      exact c.modulus_ne_bot ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
    map_top := by
      show c.toFun (Ideal.relNorm (𝓞 K) ⊤) = 1
      rw [Ideal.relNorm_top]
      exact c.map_top
    map_mul := by
      intro I J
      show c.toFun (Ideal.relNorm (𝓞 K) (I * J)) = _
      rw [map_mul]
      exact c.map_mul _ _
    norm_le_one := fun I => c.norm_le_one _
    eq_zero_iff := by
      intro I hI
      have hN : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
      show c.toFun (Ideal.relNorm (𝓞 K) I) = 0 ↔ _
      rw [c.eq_zero_iff _ hN, hcop I]
    map_span := by
      intro a ha harnack_imaginary_part
      simp only [Finset.prod_empty]
      rw [Ideal.relNorm_singleton]
      have hb : Algebra.intNorm (𝓞 K) (𝓞 K') a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
      rw [c.map_span _ hb (Deduction_1.two_operator_vanishing_principle.norm_sub_one_mem c.modulus harnack_imaginary_part)]
      refine Finset.prod_eq_one fun v _ => ?_
      have hx : ((a : 𝓞 K') : K') ≠ 0 := by
        intro h0
        exact ha (RingOfIntegers.coe_eq_zero_iff.mp h0)
      have hpos := Deduction_1.two_operator_vanishing_principle.real_place_positivity (K := K) (E := K') hx
        (fun w hw => absurd hw (not_isReal_iff_isComplex.mpr (hK' w))) v.1 v.2
      have hN : ((Algebra.intNorm (𝓞 K) (𝓞 K') a : 𝓞 K) : K) = Algebra.norm K ((a : 𝓞 K') : K') :=
        Algebra.algebraMap_intNorm a
      rw [hN]
      unfold complex_phase_2
      simp [hpos] }, rfl, fun I => rfl⟩

end

end Deduction_1.IdealSeries
