module
public import P.DiagonalBound_M89310
public import P.DvdRadicalPowNatDegree_M34158
public import P.CommonDivisorDvdDiscriminant_M68589

public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial

private lemma eq_linear_pow_of_dvd_pow {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (exists_weighted_homogeneous_monic_relation : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have h_loc_3709 : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, exists_weighted_homogeneous_monic_relation] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm h_loc_3709, mul_one]

theorem polynomial_extension_condition_40 : number_field_polynomial_estimate_46 := by
  intro G hG r hr f hf exists_weighted_homogeneous_monic_relation ten_101
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := integral_polynomial_discriminant_bound f hf (by omega)
  rw [exists_weighted_homogeneous_monic_relation] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, eq_linear_pow_of_dvd_pow hf exists_weighted_homogeneous_monic_relation hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := exists_weighted_homogeneous_monic_relation ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := ten_101 i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (discriminant_condition_5 r f g _ y hg h2 hgd exists_weighted_homogeneous_monic_relation hgf hfg hy hfi)

end Corollaries_1.NumberFieldPolynomials_4
