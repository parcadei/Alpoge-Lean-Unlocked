import P.FieldRangeLeOfRatiosGenerate_M73263
import P.DerivationFinsetProd_M47031
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial E291425
variable {κ : Type} [Field κ]

def integral_polynomial_condition_59 : Prop := uniform_lie_comparison fun _ _ f => ∀ q c k, Prime q → CommonFormallyEtaleHypersurfaceChart q → f.pull q = C c * q ^ f.d → ¬ Associated f.exists_section_derivative_matrix (q ^ k)

set_option maxHeartbeats 400000 in
theorem prime_bound_of_cubic_difference (eventually_distance_bound_of_rationality : polynomial_field_relation_condition_1) (eventually_cubic_difference_relation : intermediate_field_polynomial_condition_29) : integral_polynomial_condition_59 := fun κ _ _ _ f d2 q c k hq projective_realization_bound h ⟨u, hu⟩ => by
  obtain ⟨exists_integral_commutator_expansion, hb⟩ : ∃ exists_integral_commutator_expansion : GeneratedDegreeBound κ 2 → GeneratedDegreeBound κ 2 → GeneratedDegreeBound κ 2 → GeneratedDegreeBound κ 2, ∀ Q A B, exists_integral_commutator_expansion Q A B =
    (Matrix.of ![fun a => pderiv a Q, fun a => pderiv a A, fun a => pderiv a B]).det := ⟨_, fun _ _ _ => rfl⟩
  have hb' : ∀ Q A B, exists_integral_commutator_expansion Q A B = (pderiv 1 Q * pderiv 2 A - pderiv 2 Q * pderiv 1 A) * pderiv 0 B + (pderiv 2 Q * pderiv 0 A -
      pderiv 0 Q * pderiv 2 A) * pderiv 1 B + (pderiv 0 Q * pderiv 1 A - pderiv 1 Q * pderiv 0 A) * pderiv 2 B := fun Q A B => by
    refine (hb _ _ _).trans ((Matrix.det_fin_three _).trans ?_)
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have c0 : c * f.d ≠ 0 := mul_ne_zero (fun e => (f.singular_etale_pull_degree projective_realization_bound).1.1 (by simp [h, e])) (Nat.cast_ne_zero.2 f.d_pos.ne')
  have key : ∀ i j, q ^ (f.d - 1) * (exists_integral_commutator_expansion q (f.F i) (f.F j) * (C (c * f.d) * (u : GeneratedDegreeBound κ 2))) =
      q ^ k * (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j => by
    have : exists_integral_commutator_expansion (f.pull q) (f.F i) (f.F j) = (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det * f.exists_section_derivative_matrix := by
      refine (hb _ _ _).trans (.trans (congrArg _ (Matrix.ext fun a b => ?_)) (Matrix.det_mul _ _))
      fin_cases a
      exacts [f.pderiv_pull_eq_sum q b, ((single_dotProduct (fun l => pderiv b (f.F l)) 1 i).trans (one_mul _)).symm,
        ((single_dotProduct (fun l => pderiv b (f.F l)) 1 j).trans (one_mul _)).symm]
    rw [← hu, mul_right_comm, mul_comm f.exists_section_derivative_matrix, ← this, h, hb', hb', map_mul, map_natCast]
    simp only [pderiv_C_mul, pderiv_pow]
    ring
  obtain ⟨b, nb⟩ := not_dvd_partial_derivative hq hq.squarefree dvd_rfl
  rcases lt_trichotomy k (f.d - 1) with l | l | l
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
    have exists_monic_division_degree_bound : ∀ i j, q ∣ (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j =>
      ⟨_, mul_left_cancel₀ (pow_ne_zero k hq.ne_zero) (by rw [← key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
    obtain ⟨q', a1, -, a2⟩ := (eventually_distance_bound_of_rationality.1 κ 2 f).1 q hq
    refine nb ((a1.associated_of_dvd hq ((a2 q).1 (h ▸ (dvd_pow_self q f.d_pos.ne').mul_left _))).symm.dvd.trans ((a2 _).1 ?_))
    fin_cases b
    exacts [by simpa [Matrix.det_fin_three] using exists_monic_division_degree_bound 1 2, by simpa [Matrix.det_fin_three] using exists_monic_division_degree_bound 2 0,
      by simpa [Matrix.det_fin_three] using exists_monic_division_degree_bound 0 1]
  · obtain ⟨c', -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    have := (projective_realization_bound.2.pow k).inj_right (by rw [← hu, hc, mul_comm]; exact f.section_derivative_matrix_homogeneous.C_mul c') (pow_ne_zero k hq.ne_zero)
    exact eventually_cubic_difference_relation κ f d2 q c hq ((Nat.eq_of_mul_eq_mul_right (by omega) (l ▸ this) : q.totalDegree = 3) ▸ projective_realization_bound.2) h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
  have exists_monic_division_degree_bound : ∀ i j, q ∣ exists_integral_commutator_expansion q (f.F i) (f.F j) := fun i j => ((c0.isUnit.map C).mul u.isUnit).dvd_mul_right.1
    ⟨_, mul_left_cancel₀ (pow_ne_zero (f.d - 1) hq.ne_zero) (by rw [key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
  have := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  obtain ⟨K, _, _, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (ψ : GeneratedDegreeBound κ 2 →ₐ[κ] K), ∀ A, ψ A = 0 ↔ q ∣ A :=
    ⟨FractionRing (GeneratedDegreeBound κ 2 ⧸ Ideal.span {q}), inferInstance, inferInstance, (IsScalarTower.toAlgHom κ (GeneratedDegreeBound κ 2 ⧸ Ideal.span {q}) _).comp
      (Ideal.Quotient.mkₐ κ (Ideal.span {q})), fun A => ((IsFractionRing.to_map_eq_zero_iff (R := GeneratedDegreeBound κ 2 ⧸ Ideal.span {q})).trans
        Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton⟩
  have := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have lb : ∀ A B B', exists_integral_commutator_expansion q A (B * B') = B * exists_integral_commutator_expansion q A B' + B' * exists_integral_commutator_expansion q A B := fun A B B' => by simp only [hb', pderiv_mul]; ring
  have mem : ∀ A, ψ (f.pull A) ∈ Algebra.adjoin κ (ψ '' Set.range f.F) := fun A => by
    rw [← Set.range_comp, Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, (comp_aeval_apply f.F ψ A).symm⟩
  have z : ∀ i a, q ∣ exists_integral_commutator_expansion q (f.F i) (X a) := fun i a => by
    let D : GeneratedDegreeBound κ 2 →ₗ[κ] GeneratedDegreeBound κ 2 := ⟨⟨exists_integral_commutator_expansion q (f.F i), fun A B => by simp only [hb', map_add]; ring⟩, fun t A => by
      simp only [hb', RingHom.id_apply, smul_eq_C_mul, pderiv_C_mul]; ring⟩
    have h_loc_19161 : ∀ A, (ψ.toLinearMap ∘ₗ D) A = ψ (exists_integral_commutator_expansion q (f.F i) A) := fun A => rfl
    rw [← hψ, ← h_loc_19161]
    refine ValuedFieldExtensions_6.AdmissibleHeightParameters.derivation_vanishes_on_generated ψ (ψ.toLinearMap ∘ₗ D) (fun A B => ?_) (fun A e => ?_) (Set.range f.F)
      (Set.forall_mem_range.2 fun j => ?_) ?_
    · simp only [h_loc_19161]
      rw [lb, map_add, map_mul, map_mul]
    · rw [h_loc_19161]
      refine (hψ _).2 ?_
      obtain ⟨w, rfl⟩ := (hψ A).1 e
      exact ⟨exists_integral_commutator_expansion q (f.F i) w, (lb _ _ _).trans (by rw [hb' q _ q]; ring)⟩
    · rw [h_loc_19161]
      exact (hψ _).2 (exists_monic_division_degree_bound i j)
    · obtain ⟨p, hp, hp'⟩ := f.pull_is_integral (X a)
      refine IsIntegral.isAlgebraic ⟨p.map ((ψ.comp f.pull).codRestrict _ mem).toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ p f.pull.toRingHom ψ.toRingHom (X a)).symm.trans ((congrArg _ hp').trans (map_zero _))
  have frame_residual : (fun a => ψ (X a)) = 0 := by_contra fun e => f.linear_apply_ne_zero e (funext fun i => by
    refine (comp_aeval_apply X ψ _).symm.trans ((hψ _).2 ?_)
    rw [aeval_X_left_apply]
    refine (((Nat.cast_ne_zero (R := κ)).2 f.d_pos.ne').isUnit.map C).dvd_mul_left.1 ((hq.dvd_or_dvd ?_).resolve_left nb)
    obtain ⟨wei_121, z0⟩ := z i 0
    obtain ⟨tez_100, map_zeta_ratio_inv_action⟩ := z i 1
    obtain ⟨twm_100, determinant_product_equations_of_fintype⟩ := z i 2
    have e1 := (Fin.sum_univ_three _).symm.trans (f.hom i).sum_X_mul_pderiv
    have e2 := (Fin.sum_univ_three _).symm.trans projective_realization_bound.2.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at e1 e2
    simp [hb'] at z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    rw [map_natCast, ← e1]
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    exacts [⟨(q.totalDegree : GeneratedDegreeBound κ 2) * pderiv 0 (f.F i) + X 1 * twm_100 - X 2 * tez_100, by
      linear_combination pderiv 0 (f.F i) * e2 + X 1 * determinant_product_equations_of_fintype - X 2 * map_zeta_ratio_inv_action⟩, ⟨(q.totalDegree : GeneratedDegreeBound κ 2) * pderiv 1 (f.F i) + X 2 * wei_121 - X 0 * twm_100, by
      linear_combination pderiv 1 (f.F i) * e2 + X 2 * z0 - X 0 * determinant_product_equations_of_fintype⟩, ⟨(q.totalDegree : GeneratedDegreeBound κ 2) * pderiv 2 (f.F i) + X 0 * tez_100 - X 1 * wei_121, by
      linear_combination pderiv 2 (f.F i) * e2 + X 0 * map_zeta_ratio_inv_action - X 1 * z0⟩])
  obtain ⟨w, hw⟩ := (hq.associated_of_dvd X_prime ((hψ _).1 (congrFun frame_residual 0))).symm.dvd.trans ((hψ _).1 (congrFun frame_residual 1))
  simpa using congrArg (eval (Pi.single 1 1)) hw

end AlgebraicCoordinates_1.admissible_local_sections
