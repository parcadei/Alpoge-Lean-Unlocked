import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem principal_ideal_multiplicity (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ V : Kˣ →* Multiplicative (S → ℤ), ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {x}) p.1 : ℤ) := by
  classical
  let w : S → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun p =>
    ⟨p.1, (hS p.1 p.2).isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField (hS p.1 p.2) (RingOfIntegers.not_isField K)⟩
  have commuting_matrix_polynomial_relation : ∀ u : Kˣ, FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) ≠ 0 := fun u =>
    FractionalIdeal.spanSingleton_eq_zero_iff.not.mpr u.ne_zero
  refine ⟨MonoidHom.mk' (fun u : Kˣ => Multiplicative.ofAdd (fun p : S =>
      FractionalIdeal.count K (w p) (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (u : K)))) ?_, ?_⟩
  · intro a b
    apply Multiplicative.toAdd.injective
    funext p
    simp only [Units.val_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K (w p) (commuting_matrix_polynomial_relation a) (commuting_matrix_polynomial_relation b)]
  · intro x u h_loc_24253 p
    have hx : x ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [h_loc_24253]; simp)
    have blo_104 : Ideal.span {x} ≠ 0 := by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hx
    rw [MonoidHom.mk'_apply, toAdd_ofAdd]
    rw [h_loc_24253, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K (w p) blo_104]
    unfold two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector
    congr 1
    show (Associates.mk p.1).count (Associates.mk (Ideal.span {x})).factors = _
    rw [Associates.factors_mk _ blo_104,
      Associates.count_some (Associates.irreducible_mk.mpr (w p).irreducible),
      ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors',
      UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 K)))]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
