import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.IsIntegralOfPrimeLocalTests_M50720
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H
open finite_scale_index finite_scale_index.H NumberFieldPolynomials_5 MvPolynomial analytic_descent_1
open SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 (zero_free_polydisc_mul_1 zero_free_polydisc_pow zero_free_polydisc_variable closed_projective_embedding_mono)
open scoped IntermediateField

theorem finite_family_condition_holds_5 : bounded_dependent_valuation_witness := fun D K R definable_vector_combination hr cl ⟨h_loc_4676, a₀, z₀, m, hm, c, hc, cont_diff_at_smul_fderiv_apply⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, le_one_sub_inv_mul, -⟩ := PolynomialMethods.K.box_parametrization_principle.exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} definable_vector_combination fun _ h => h
  have m0 : ℚ⟮h_loc_4676⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have tendsto_inv_pow_at_top_zero : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have evr_100 : b ≤ A 1 R := hb.le
  rw [← hb] at le_one_sub_inv_mul
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, is_dependent_over_set R z → SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.ZeroFreePolydisc g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : is_dependent_over_set R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, rfl⟩ := le_one_sub_inv_mul z h
    have eva_104 := fun i => (PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds b _ (PolynomialMethods.K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (definable_formula_exists_arrays i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (eva_104 i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨monomial_sum_bound (fun i k => zero_free_polydisc_mul_1 (zero_free_of_affine_coefficients ?_)
      (closed_projective_embedding_mono (zero_free_polydisc_pow (zero_free_polydisc_variable _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (eva_104 i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le bracket_quadratic_form_le), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, exists_uniform_power_bound_1 a1 (level_bound_mono (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (cont_diff_at_smul_fderiv_apply Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      exists_independent_descent := fun σ x x' u e => Λ.exists_independent_descent σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ h_loc_4676))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear le_one_sub_inv_mul a3 a1 a2 m0 cont_diff_at_smul_fderiv_apply hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine closed_projective_embedding_mono (monomial_sum_bound (X := (R + 1) ^ K.r 3) (fun ν n => zero_free_polydisc_mul_1 (hg _ ((p1 P k').2 ν)).1 (polynomial_bounds_prod _ fun i _ => closed_projective_embedding_mono
      (zero_free_polydisc_pow (zero_free_polydisc_variable _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.IntermediateFieldIntegrality_2.transfer_mem_product_iff.2 (dg ν n)).trans N.IntermediateFieldIntegrality_2.card_le_valuation_sublevel_card).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end PolynomialMethods.H
