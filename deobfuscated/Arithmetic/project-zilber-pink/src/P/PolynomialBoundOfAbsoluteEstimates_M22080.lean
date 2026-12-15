import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ExistsQuarticDuplicationMatrix_M80280

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.PolynomialEvaluation_5
open MvPolynomial PolynomialMethods.K AckermannBounds_1 finite_scale_index finite_scale_index.Z finite_scale_index.H
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem polynomial_bound_of_absolute_estimates (f1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (absolute_value_of_valuation_closure : compatible_ring_lift_degree_bounds) (ideal_condition_of_chordal_distance : relation_ideal_span_zero_free_polydisc) : archimedean_height_bound := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ Alg_100 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : bounded_automorphy_condition (A 12 R) fun y => y ∈ upper_half_plane_quadruple η := expression_bound_mono (zero_locus_bound (scale_estimate_of_bounds o (le_expanded_bound_of_level_le 11 R)) (n.trans (le_expanded_bound_of_level_le 11 R)) (ideal_condition_of_chordal_distance s κ η I R o n pre)) (iterate_bound_succ 11 R).ge
  have l := le_expanded_bound_of_level_le 1 R
  have l' := le_expanded_bound_of_level_le 21 R
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun t => (h t).2.elim fun Q => absolute_value_of_valuation_closure s κ η I (A 1 R) (scale_estimate_of_bounds o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (eventually_cubic_difference_relation (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (scale_add 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, scale_add]; exact stage_bound_mono_1 (by omega) R
  replace v := expression_bound_mono v (stage_bound_mono_1 (show 12 ≤ 21 by omega) R)
  rw [e] at definable_formula_exists_arrays eva_104
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [eva_104 t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ upper_half_plane_quadruple η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (polynomial_relation_ideal Alg_100 η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, polynomial_locus_presentation (fun y => y ∈ upper_half_plane_quadruple η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (bracket_quadratic_form_le t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (bracket_quadratic_form_le t).1 (definable_formula_exists_arrays t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, H⟩ := exists_quartic_duplication_matrix (scale_estimate_of_bounds o l') (n.trans l') (hτ.trans l') v (fun t => zero_free_polydisc_mono (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', zero_free_polydisc_mono p1 k, zero_free_polydisc_mono p2 k, fun m => y2 (by have := mixed_anticommutator_eq_scaled_delta _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (projective_scaling_pos (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((le_expanded_bound_of_level_le 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact zero_free_polydisc_mono (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact zero_free_polydisc_const (Int.cast_one (R := ℂ) ▸ exists_int_eq_coordinate (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ zero_free_polydisc_const (zero_is_dependent w)

end PolynomialMethods.Z.PolynomialEvaluation_5
