import P.LocalBoundAeval_M11120
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators

open w_arith.IntermediateFieldIndependence_2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem regular_away_from_distinguished_place [IsCurveFunctionField k F] (hL : Bou_101) {P : Place_1 k F} {E : CartierDivisor k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ galois_double_theta_translate k E) {Q : Place_1 k F} (hQ : Q ≠ P) :
    Q.finrank_le_sum_local_contributions 0 h := by
  have := (hL.algebraic_extension_condition_1 k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem reduction_zero_iff_order [IsCurveFunctionField k F] (hL : Bou_101) (Q : Place_1 k F) {h : F} (hh : Q.finrank_le_sum_local_contributions 1 h) :
    Q.val h = 0 :=
  Q.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (by simpa using hh)

theorem regular_of_sub_constant_regular [IsCurveFunctionField k F] (hL : Bou_101) (Q : Place_1 k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.finrank_le_sum_local_contributions m (h - algebraMap k F c)) : Q.finrank_le_sum_local_contributions 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.to_add_valuation_1 k F Q 0 _ _ (Q.place_order_antitone hm hh) (Q.constant_regular_at_place hL.field_algebra_condition c)

theorem local_quotient_estimate [IsCurveFunctionField k F] (hL : Bou_101) (Q : Place_1 k F) {z h : F} (hz : Q.valuation_pow_degree_le_of_total_degree_le z = 1) {m : ℤ}
    (hh : Q.finrank_le_sum_local_contributions (m + 1) h) : Q.finrank_le_sum_local_contributions m (h / z) := by
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    rw [Q.valuation_eq_exp_neg_order] at hz
    exact absurd hz (by norm_num)
  have hi : Q.finrank_le_sum_local_contributions (-1) z⁻¹ := Or.inr (by rw [Q.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz])
  have := Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem exists_place_with_prescribed_residues [IsCurveFunctionField k F] (hL : Bou_101) (P : Place_1 k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (h_loc_19040 : (∃ Q : Place_1 k F, ∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : Place_1 k F, (∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : Place_1 k F, (∀ i, Q'.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.finrank_le_sum_local_contributions 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : Place_1 k F, (∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (Place_1 k F)) (τ : Place_1 k F → F),
      (∀ Q ∈ S, ∀ i, Q.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.finrank_le_sum_local_contributions 0 (τ Q)) ∧
      ∀ E : CartierDivisor k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : galois_double_theta_translate k E →ₗ[k] k,
        (∀ h : galois_double_theta_translate k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : galois_double_theta_translate k E, (∀ Q ∈ S, Q.finrank_le_sum_local_contributions 2 (h : F)) → lam h = 0) ∧
        (∀ h : galois_double_theta_translate k E, (∀ Q ∈ S, Q.finrank_le_sum_local_contributions 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := h_loc_19040
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hC := hL.field_algebra_condition
  have hV := hL.field_extension_condition_31
  have exists_mvpolynomial_of_bivariate : ∀ R : Place_1 k F, (∀ i, R.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.transfer_of_surjective_reindexing hM hA hC hV
      (local_contribution_of_polynomial_approximation hL R v p (fun i => regular_of_sub_constant_regular hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : Place_1 k F, (∀ i, Q'.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', eva_108⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.finrank_le_sum_local_contributions 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.constant_regular_at_place hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : Place_1 k F, (∀ i, R.finrank_le_sum_local_contributions 1 (v i - algebraMap k F (p i))) →
        ∀ h : galois_double_theta_translate k E, R.finrank_le_sum_local_contributions 0 (h : F) := fun R hR h => regular_away_from_distinguished_place hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.has_value_at_add hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.has_value_at_add hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.residue_congr_mul hM hA hC hV (Q.constant_regular_at_place hC c) (hreg Q hQ h),
        Q'.residue_congr_mul hM hA hC hV (Q'.constant_regular_at_place hC c) (hreg Q' hQ' h),
        Q.constant_mem_and_eval hM hA hC hV, Q'.constant_mem_and_eval hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, exists_mvpolynomial_of_bivariate Q hQ g, exists_mvpolynomial_of_bivariate Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [reduction_zero_iff_order hL Q (Q.place_order_antitone (by norm_num) (hh Q (by simp))),
        reduction_zero_iff_order hL Q' (Q'.place_order_antitone (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [eva_108, ite_false, sub_zero] at h0
      rw [Q.transfer_of_surjective_reindexing hM hA hC hV (c := 1) (by simpa using Q.place_order_antitone (by norm_num) h1),
        reduction_zero_iff_order hL Q' (Q'.place_order_antitone (by norm_num) h0), sub_zero]
  · push Not at h2
    have h_le_3344 := huniq Q hQ h2
    have hz := Q.rec_101 hL.algebraic_extension_condition_3
    have h_loc_8439 := Q.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
    refine ⟨{Q}, fun _ => Q.exists_bounded_homogeneous_reduction, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.finrank_le_sum_local_contributions 0 Q.exists_bounded_homogeneous_reduction
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : galois_double_theta_translate k E, Q.finrank_le_sum_local_contributions 0 (h : F) := fun h => regular_away_from_distinguished_place hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.finrank_le_sum_local_contributions 0 h → Q.finrank_le_sum_local_contributions 0 ((h - algebraMap k F (Q.val h)) / Q.exists_bounded_homogeneous_reduction) :=
      fun h hh => local_quotient_estimate hL Q hz (by simpa using Q.sub_residue_mem_next hV hh)
    let orbit_coordinate_index : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.exists_bounded_homogeneous_reduction)
    refine ⟨{ toFun := fun h => orbit_coordinate_index h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, orbit_coordinate_index]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.exists_bounded_homogeneous_reduction =
          ((h : F) - algebraMap k F (Q.val h)) / Q.exists_bounded_homogeneous_reduction +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.exists_bounded_homogeneous_reduction := by
        rw [Q.has_value_at_add hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.has_value_at_add hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, orbit_coordinate_index]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.exists_bounded_homogeneous_reduction =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.exists_bounded_homogeneous_reduction) := by
        rw [Q.residue_congr_mul hM hA hC hV (Q.constant_regular_at_place hC c) (hreg h), Q.constant_mem_and_eval hM hA hC hV, map_mul]
        ring
      rw [e, Q.residue_congr_mul hM hA hC hV (Q.constant_regular_at_place hC c) (hq _ (hreg h)), Q.constant_mem_and_eval hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, orbit_coordinate_index]
      rw [hg, exists_mvpolynomial_of_bivariate Q hQ g]
      refine reduction_zero_iff_order hL Q (local_quotient_estimate hL Q hz ?_)
      simpa using local_contribution_of_polynomial_approximation hL Q v p (fun i => regular_of_sub_constant_regular hL Q zero_le_one (hQ i)) h_le_3344 g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, orbit_coordinate_index]
      have h2' := hh Q (by simp)
      rw [reduction_zero_iff_order hL Q (Q.place_order_antitone (by norm_num) h2'), map_zero, sub_zero]
      exact reduction_zero_iff_order hL Q (local_quotient_estimate hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, orbit_coordinate_index]
      have h2' := hh Q (by simp)
      have coordinate_height_bound_one : Q.finrank_le_sum_local_contributions 1 Q.exists_bounded_homogeneous_reduction := Or.inr (by rw [hz])
      have h1 : Q.finrank_le_sum_local_contributions 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.exists_bounded_homogeneous_reduction) + Q.exists_bounded_homogeneous_reduction := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.place_order_antitone (by norm_num) h2') coordinate_height_bound_one
      rw [reduction_zero_iff_order hL Q h1, map_zero, sub_zero]
      apply Q.transfer_of_surjective_reindexing hM hA hC hV
      have e : (h : F) / Q.exists_bounded_homogeneous_reduction - algebraMap k F 1 = ((h : F) - Q.exists_bounded_homogeneous_reduction) / Q.exists_bounded_homogeneous_reduction := by
        rw [map_one, sub_div, div_self h_loc_8439]
      rw [e]
      exact local_quotient_estimate hL Q hz (by simpa using h2')

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators
