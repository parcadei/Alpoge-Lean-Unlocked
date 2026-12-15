import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace intermediate_field_algebra_1

theorem root_pow_of_dvd {K : Type} [Field K] (n : ℕ) (f : K) (g : K[X]) (hdvd : g ∣ X ^ n - C f) :
    (AdjoinRoot.root g) ^ n = algebraMap K (AdjoinRoot g) f := by
  have h0 : aeval (AdjoinRoot.root g) (X ^ n - C f) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  simpa [sub_eq_zero] using h0

theorem linear_independent_smul_generator {K : Type} [Field K] (n : ℕ) (f : K) (hn : 0 < n) (hf : power_nonresonance n f)
    (g : K[X]) (hg : Irreducible g) (hdvd : g ∣ X ^ n - C f) :
    finrank K (AdjoinRoot g) = n := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  have : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have hle : finrank K (AdjoinRoot g) ≤ n := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim]
    have h := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hn f)
    rwa [natDegree_X_pow_sub_C] at h
  have hpos : 0 < finrank K (AdjoinRoot g) := Module.finrank_pos
  by_contra eva_108
  apply hf _ (Algebra.norm K (AdjoinRoot.root g)) hpos (lt_of_le_of_ne hle eva_108)
  rw [mul_comm 2 n, pow_mul, ← map_pow, root_pow_of_dvd n f g hdvd, Algebra.norm_algebraMap]
  ring

end intermediate_field_algebra_1

theorem intermediate_field_algebra_1 : global_absolute_condition := by
  intro K _ n f hn hf
  have eva_108 : (X ^ n - C f : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn f
  have h_loc_6260 : ¬ IsUnit (X ^ n - C f : K[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_sub_C] at h
    omega
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_6260 eva_108
  have := Fact.mk hg
  exact ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g,
    intermediate_field_algebra_1.root_pow_of_dvd n f g hdvd, IntermediateField.adjoin_root_eq_top g,
    intermediate_field_algebra_1.linear_independent_smul_generator n f hn hf g hg hdvd⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
