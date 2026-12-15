import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.ProdMaximalLeIffMem_M16968

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_extension_of_finite_order {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : IdealCharacterData K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ two_operator_vanishing_principle.ideal_galois_condition K L p ∧ c.toFun p = ψ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p) := by
  obtain ⟨L, ist_101, ite_101, ite_102, fou_104, hab, ψ, a, ha, -, h⟩ :=
    Deduction_1.IdealSeries.differential_continuity_condition_2.primitive_root_auxiliary_ideals hn hζ c hc ∅ (by simp)
  exact ⟨L, ist_101, ite_101, ite_102, fou_104, hab, ψ, a, ha, h⟩

end

end Deduction_1.IdealSeries
