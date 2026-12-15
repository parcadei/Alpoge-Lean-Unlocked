import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M01800

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial

theorem valuation_transfer_of_reduction_and_atlas : ReductionAndAtlasHypotheses → local_expansion_over_valuation_subrings → intermediate_field_valuation_condition_64 := by
  intro o fb N n d a b K _ _ I 𝒯 a0 exi_122 local_congruence_of_intertwining ln fin transfer_invariant_valuation_predicate
  have admissible_polynomial_family_estimate := o.finite_field_condition_2
  rcases o.integral_ideal_condition_8 N n d a b K I a0 local_congruence_of_intertwining ln with rfl | ⟨t, -, F, exists_iterate_stable_prime_subset, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : exists_nsmul_mem_lattice_span (⊥ : Ideal (is_polynomial_map N K)) = ⊥ := le_bot_iff.1 fun f h => (local_congruence_of_intertwining.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [sum_bilinear_columns_mul_transpose] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.field_valuation_condition_17 t N d
  have h_loc_14582 := ((admissible_polynomial_family_estimate t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 exists_iterate_stable_prime_subset
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 exi_122 exists_iterate_stable_prime_subset fin fun T hT O hO h_loc_9731 => by
    obtain ⟨g₁, m₁⟩ := transfer_invariant_valuation_predicate T hT O hO h_loc_9731
    obtain ⟨r₁, i₁⟩ := ((admissible_polynomial_family_estimate t N n d a b K F).1 exists_iterate_stable_prime_subset).1 g₁
    obtain ⟨u, pu⟩ := ((o.field_valuation_condition t N n d a b K O _ r₁.multiadditive_extension).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((admissible_polynomial_family_estimate t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (SmoothHypersurfaces_1.PolynomialGrowth.valuation_eq_one_iff_not_lt O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos exists_iterate_stable_prime_subset.pos)
    have family_projection_1 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos exists_iterate_stable_prime_subset.pos).ne'])
    refine ⟨_, Units.mk0 ρ family_projection_1 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.matrix_action_on_polynomial t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.matrix_action_on_polynomial t N _ _).2.2.2.1 d h_loc_14582.multiadditive_extension).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.exists_ratio_generators t N d).1
  refine ⟨p, m, τ, π, h, Set.range (exists_ratio_generators d (matrix_action_on_polynomial h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : exists_ratio_generators d (map (algebraMap K (AlgebraicClosure K)) F) = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K _) (exists_ratio_generators d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hj]
    have e₂ : (eval_eq_zero_of_mapped_theta_vanishing d F).map (map (algebraMap K (AlgebraicClosure K))) = eval_eq_zero_of_mapped_theta_vanishing d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [eval_eq_zero_of_mapped_theta_vanishing, eval_eq_zero_of_mapped_theta_vanishing, e₁, ((o.gen N K _ (exists_ratio_generators d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((admissible_polynomial_family_estimate t N n d a b _ _).1 h_loc_14582).1 h).2]
    exact Iff.rfl

end ProjectiveVarieties_1
