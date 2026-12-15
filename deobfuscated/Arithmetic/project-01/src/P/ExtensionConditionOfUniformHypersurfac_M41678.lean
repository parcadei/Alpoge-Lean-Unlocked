import P.EffectiveReductionBounds_M29186
import P.ExistsUniformValuationBoundOfIsAlgebra_M06740

set_option autoImplicit false
open IntermediateField Set UniformBounds_1 UniformBounds_1.ValuationBasis_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.K

theorem singleton_height_bound_iff.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : extension_valuation_condition k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : ExtensionData.local_derivation_condition_1 O u i D ↔ is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i) ∧ OrthogonalTripotentDecomposition u D := by
  refine ⟨fun ⟨tb, du, un, derivation_residue_set⟩ => ?_, fun ⟨exists_monic_division_degree_bound, un, exists_valuation_comparison_family⟩ => ⟨exists_monic_division_degree_bound.1, Matrix.ext fun a b => (exists_valuation_comparison_family.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (sub_is_relative_derivation_iff O un.1).symm, exists_monic_division_degree_bound.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, derivation_residue_set⟩, ⟨n0, l, fun a h => (sub_is_relative_derivation_iff O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem extension_condition_of_uniform_hypersurfaces : UniformHypersurfaceHypotheses → subfield_valuation_condition_2 → ExtensionData.subfield_valuation_condition_2 := by
  intro o tb k K _ _ _ _ n m q z y μ π coordinate_bound_of_growth top exists_common_pullback_ring m1 fin h_loc_21154 t0 t1
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (AlgebraicClosure ℚ) k
  have fg : extension_valuation_condition k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, exists_valuation_comparison_family⟩ := exists_fraction_of_adjoin_eq o.exists_homogeneous_of_bounded_polynomial fg exists_common_pullback_ring
  obtain ⟨M, M0, g, symmetric_shear_conjugation, hg⟩ := tb k K n q z D y μ exists_valuation_comparison_family ⟨top, m1, fin⟩ n m z π coordinate_bound_of_growth exists_common_pullback_ring.isAlgebraic_field h_loc_21154
    fun O u i D' exists_monic_division_degree_bound un transform_polynomial_pair I => by
      obtain ⟨β, hβ, exi_122, e⟩ := exists_valuation_eq_height z O
      have d := (singleton_height_bound_iff.iff fg).2 ⟨exists_monic_division_degree_bound, un, transform_polynomial_pair⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← sub_is_relative_derivation_iff O (inv_ne_zero exi_122), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [sum_bilinear_columns_mul_transpose, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → ExtensionData.IsForm_1 k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨exists_monic_division_degree_bound, un, transform_polynomial_pair⟩ := (singleton_height_bound_iff.iff fg).1 d
    have bounded_complexity_of_uniform_implication := (o.dvd_of_frequently_pow_dvd k K fg _ O u i exists_monic_division_degree_bound).1
    have h := ((o.finite_bound_of_analytic_condition k K fg _ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 u i M _ _ exists_monic_division_degree_bound un).1
      ((hg O bounded_complexity_of_uniform_implication _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨eventually_eq_of_equal_invariants, sec_103⟩ := wei_130 o.exists_homogeneous_of_bounded_polynomial exists_valuation_comparison_family transform_polynomial_pair
    have derivation_coordinate_eq_sum : eval_complexity_bound D z = 1 := by
      rw [eval_complexity_bound, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (exists_valuation_comparison_family.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← sub_is_relative_derivation_iff O (pow_ne_zero _ eventually_eq_of_equal_invariants)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (eval_complexity_bound D u)⁻¹ from eq_inv_of_mul_eq_one_right ((sec_103 z).symm.trans derivation_coordinate_eq_sum)]
    ring
  exact ⟨M, M0, g, symmetric_shear_conjugation, by simpa using key 1 fun O => (map_one _).trans_le (one_le_height _ _), fun a => key _ fun O => log_height_le_of_comparison z O a⟩

end ProjectiveVarieties_1.K
