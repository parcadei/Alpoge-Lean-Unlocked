import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finsupp_submodule_valuation : polynomial_congruence_condition := by
  intro hC h_arg_4668 hN hL hK analytic_condition_12 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, h_mem_758, h_loc_22238, rfl⟩ := hN k F F (galois_double_theta_translate k E) (galois_double_theta_translate k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have tan_101 : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.valuation_pow_degree_le_of_total_degree_le (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.valuation_pow_degree_le_of_total_degree_le (q l₀) with he
  have stable_subspace_of_commuting_span : ∀ l, e ≤ P.valuation_pow_degree_le_of_total_degree_le (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, h_arg_1991⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have h_loc_14676 : ∀ f, P.finrank_le_sum_local_contributions 0 f → P'.finrank_le_sum_local_contributions 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.filtration_iff_le_valuation h0).1 hf
  have h_loc_18113 : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.exists_bounded_homogeneous_reduction with h_arg_10601
  have ht : P.valuation_pow_degree_le_of_total_degree_le t = 1 := P.rec_101 hC.algebraic_extension_condition_3
  have exc_101 : t ≠ 0 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  set q' : Fin r → F := fun l => q l * t ^ (-e) with h_arg_969
  have h_ne_zero_1227 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (tan_101 l) (zpow_ne_zero _ exc_101)
  have h_loc_11641 : ∀ l, P.valuation_pow_degree_le_of_total_degree_le (q' l) = P.valuation_pow_degree_le_of_total_degree_le (q l) - e := fun l => by
    show P.valuation_pow_degree_le_of_total_degree_le (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (tan_101 l) (zpow_ne_zero _ exc_101), P.valuation_exponent_zpow_1 hM exc_101, ht]; ring
  have h_loc_13542 : ∀ l, P.finrank_le_sum_local_contributions 0 (q' l) := fun l => (P.filtration_iff_le_valuation (h_ne_zero_1227 l)).2 (by rw [h_loc_11641]; linarith [stable_subspace_of_commuting_span l])
  have hlo_172 : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [h_arg_969, mul_assoc, ← zpow_add₀ exc_101, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with h_arg_12545
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.sub_residue_mem_next hC.field_extension_condition_31 (h_loc_13542 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.filtration_iff_le_valuation (h_ne_zero_1227 l₀), h_loc_11641] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with h_arg_5646
  have h_loc_21911 : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [h_arg_5646, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FrameFields.tensor_embedding_apply, hlo_172 l, map_mul, map_zpow₀]
    ring
  have h_le_3704 : P'.finrank_le_sum_local_contributions 0 w := P'.local_bound_sum hC.to_add_valuation_1 _ 0 _ fun l _ => by
    simpa using P'.place_bound_const_mul hM (P'.constant_regular_at_place hC.field_algebra_condition _) (h_loc_14676 _ (h_loc_13542 l))
  have h_loc_14230 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.transfer_of_surjective_reindexing hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [h_arg_5646, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_arg_1991 _ (h_loc_13542 l), map_smul, Algebra.smul_def, h_arg_12545]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.local_bound_sum hC.to_add_valuation_1 _ 1 _ fun l _ => ?_
    simpa using P'.place_bound_const_mul hM (P'.constant_regular_at_place hC.field_algebra_condition _) (P'.sub_residue_mem_next hC.field_extension_condition_31 (h_loc_14676 _ (h_loc_13542 l)))
  have height_cons_one_le_sum : P'.val w ≠ 0 := by
    rw [h_loc_14230]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => height_cons_one_le_sum (by
    rw [h]; exact P'.transfer_of_surjective_reindexing hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 0) (Or.inl (by simp)))
  have h_loc_15247 : P'.valuation_pow_degree_le_of_total_degree_le w = 0 := by
    have h0 := (P'.filtration_iff_le_valuation hw0).1 h_le_3704
    by_contra eva_108
    apply height_cons_one_le_sum
    exact P'.transfer_of_surjective_reindexing hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have h_ne_zero_380 : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (h_loc_18113 t exc_101)
  have h_loc_15401 : P'.valuation_pow_degree_le_of_total_degree_le (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [h_loc_21911, hM Q.Φ Q.G P' _ _ h_ne_zero_380 hw0, P'.valuation_exponent_zpow_1 hM (h_loc_18113 t exc_101), hP t, ht, h_loc_15247]
    ring
  have h_loc_22390 : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [h_loc_21911]; exact mul_ne_zero h_ne_zero_380 hw0
  have h_loc_5202 : -E P ≤ e := (P.filtration_iff_le_valuation (tan_101 l₀)).1 ((hC.algebraic_extension_condition_1 k F _ _).1 (h_loc_22238 l₀) P)
  set E₁ : CartierDivisor k F := E + Finsupp.single P (-e - E P) with h_loc_9427
  have h_mem_350 : ∀ l, q l ∈ galois_double_theta_translate k E₁ := by
    intro l
    refine (hC.algebraic_extension_condition_1 k F _ _).2 fun P'' => ?_
    by_cases h_loc_18133 : P'' = P
    · rw [h_loc_18133, h_loc_9427, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.filtration_iff_le_valuation (tan_101 l)).2 (by have := stable_subspace_of_commuting_span l; omega)
    · rw [h_loc_9427, Finsupp.add_apply, Finsupp.single_eq_of_ne h_loc_18133, add_zero]
      exact (hC.algebraic_extension_condition_1 k F _ _).1 (h_loc_22238 l) P''
  set D₀ : CartierDivisor k F := (12 : ℤ) • X.K - E with h_loc_8654
  set D₁ : CartierDivisor k F := (12 : ℤ) • X.K - E₁ with h_le_6526
  have h_ne_zero_105 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
  have h_loc_1026 := hC.algebraic_extension_condition_2 k F X
  have h_loc_21260 : D₀.finrank_adjoin_le_card_of_galois_labels = 12 * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) - E.finrank_adjoin_le_card_of_galois_labels := by rw [h_loc_8654, total_degree_aeval_le_of_affine_1, galois_rank_mul, h_loc_1026]
  have h_loc_18111 : D₁.finrank_adjoin_le_card_of_galois_labels = 12 * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) - (E.finrank_adjoin_le_card_of_galois_labels - e - E P) := by
    rw [h_le_6526, h_loc_9427, total_degree_aeval_le_of_affine_1, galois_rank_mul, h_loc_1026, support_partial_degree_add, weight_single_1]; ring
  obtain ⟨-, -, -, h_le_6615, -, -, -⟩ := (h_arg_4668 k F X).2 D₀
  obtain ⟨η, hη, hlt_103⟩ := h_le_6615 (by rw [h_loc_21260]; linarith)
  obtain ⟨-, -, -, -, h_loc_6085, -, -⟩ := (h_arg_4668 k F X).2 D₁
  obtain ⟨η', complex_coordinates, h_lt_1001, h_arg_2094⟩ := h_loc_6085 (by rw [h_loc_18111]; linarith) P
  have h_loc_15888 : D₁ P = 12 * X.K P + e := by
    rw [h_le_6526, h_loc_9427]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine tmul_mem_box ?_ ?_
    · have := ((h_arg_4668 k F X).2 D₀).2.1 E η hη (u l) (h_mem_758 l)
      rwa [h_loc_8654, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((h_arg_4668 k F X).2 D₁).2.1 E₁ η' complex_coordinates (q l) (h_mem_350 l)
      rwa [h_le_6526, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ det_eq_weight_two_minor).1
    rwa [one_smul] at this
  · have h_ne_zero_600 : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => hlt_103 (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, FrameFields.tensor_embedding_apply, map_zero] at this
    exact mul_ne_zero (mul_ne_zero h_ne_zero_600 (h_loc_18113 η' h_lt_1001)) h_loc_22390 this
  · have h_ne_zero_600 : Q.i η ≠ 0 := fun h => hlt_103 (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact h_ne_zero_600
    rw [map_mul, FrameFields.tensor_embedding_apply, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (h_loc_18113 η' h_lt_1001)) h_loc_22390,
      hM Q.Φ Q.G P' _ _ hc (h_loc_18113 η' h_lt_1001), hC.field_algebra_condition Q.Φ Q.G P' _ h_ne_zero_600, hP η', h_loc_15401]
    rw [h_loc_15888] at h_arg_2094
    linarith

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
