import P.PowerSeriesEvaluationCondition_M24435
import P.IsIntegralOfPrimeLocalTests_M04683

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.ValuedSubfields_1
open Polynomial

theorem dependent_inv {K : Type} [Field K] {R : ℕ} {z : K} (h : is_dependent_over_set R z) : is_dependent_over_set R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; exi_104 a c b e
theorem dependent_map {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : is_dependent_over_set R z) : is_dependent_over_set R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem dependent_of_injective_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : is_dependent_over_set R (f z)) : is_dependent_over_set R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem arithmetic_valuation_condition_holds : arithmetic_valuation_condition := fun R z h => by
  have n : ∀ w : ℂ, is_dependent_over_set R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => isi_100 a c e
  have d : ∀ q : ℚ, is_dependent_over_set R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, dependent_inv h, fun σ => dependent_map σ.toRingHom h, i,
    fun p hp l V v => pow_mul_mem_of_span_mul_le v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (dependent_inv h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : is_dependent_over_set R q := dependent_of_injective_map (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (dependent_inv k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end PolynomialMethods.K.ValuedSubfields_1
