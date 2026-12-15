import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_finsupp_bound : valuation_matrix_condition_7 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.exists_map_of_projective_relations.has_100
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have transfer_invariant_valuation_predicate := T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.exists_map_of_projective_relations.form.frame_valuation L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have symmetric_shear_conjugation : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.exists_finite_bihomogeneous_relations L Ω F t hB X b S M hM β).2.1
    simp [h, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] at this
  have weierstrass_invariants_and_torsion_mem : ∀ (n : ℕ) q β x, M.Over x β → (x.finrank_le_sum_local_contributions 0 (q * M.gen X β ^ n) ↔ x.finrank_le_sum_local_contributions (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, Place_1.finrank_le_sum_local_contributions]
    · have := (transfer_invariant_valuation_predicate β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.filtration_iff_le_valuation hq, x.filtration_iff_le_valuation (mul_ne_zero hq (pow_ne_zero _ (symmetric_shear_conjugation β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ exists_ball_differentiable_scaled_chart X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.Pol_101 β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (weierstrass_invariants_and_torsion_mem n q β x hx).mpr ((hC.algebraic_extension_condition_1 Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (transfer_invariant_valuation_predicate β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (transfer_invariant_valuation_predicate β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.algebraic_extension_condition_1 Ω F _ q).mpr fun x =>
        (weierstrass_invariants_and_torsion_mem n q _ x (M.over_specialization x)).mp ((h _).1 x (M.over_specialization x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.algebraic_field_condition_1 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (transfer_invariant_valuation_predicate ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.field_algebra_condition_18 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, div_eq_mul_inv]
  · refine property_of_mem_valuation_locus (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end w_arith.ValuedFieldExtensions_5.Loc
