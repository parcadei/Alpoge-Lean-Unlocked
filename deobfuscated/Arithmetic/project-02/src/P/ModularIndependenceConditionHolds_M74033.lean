import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_condition_holds : modular_independence_condition_2 := by
  intro hC hS hB hF L _ S submodule_valuation_law
  obtain ⟨hd, hcu, hgen, h_le_8549, h_arg_5286, h_loc_2874, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : Place_1 L (S.K i), P.finrank_le_sum_local_contributions (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.algebraic_extension_condition_1 L _ _ y]
  have h_loc_24894 : ∀ i P, S.component_divisor i P = 0 ∨ S.component_divisor i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.filtration_data_of_injective_cast, S.component_divisor β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ n y, β.2.finrank_le_sum_local_contributions n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.finrank_le_sum_local_contributions (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [Place_1.finrank_le_sum_local_contributions]
    have symmetric_shear_conjugation := zpow_ne_zero 2 (hgen β).1
    rw [β.2.filtration_iff_le_valuation h0, β.2.filtration_iff_le_valuation (mul_ne_zero h0 symmetric_shear_conjugation), hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h0 symmetric_shear_conjugation,
      β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.component_divisor i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.filtration_data_of_injective_cast, β.2.finrank_le_sum_local_contributions 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.monodromy_comparison_condition → L), ∀ q ∈ U, ∀ β ∈ S.filtration_data_of_injective_cast,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.monodromy_comparison_condition → L)
      ⟨⟨fun q β => if β ∈ S.filtration_data_of_injective_cast then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.exists_integral_fraction_of_valuation_le_one hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.FilteredRationalSection 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.filtration_data_of_injective_cast, r q β = r q (S.adj_100 β) := fun q => by
    rw [h_loc_2874 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.adjoint_mem_iff.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.adjoint_mem_iff.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.filtration_data_of_injective_cast, r q β = 0 ↔ β.2.finrank_le_sum_local_contributions (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.place_val_eq_zero_iff hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have exists_character_of_lie_compatibility : ∀ i (E : CartierDivisor L (S.K i)), (∀ P, E P ≤ 2 * S.component_divisor i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.filtration_data_of_injective_cast, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.place_order_antitone (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.place_order_antitone (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.filtration_data_of_injective_cast, S.gen β ^ (2 : ℤ) = (β.2.exists_bounded_homogeneous_reduction / (S.X β.1).D β.2.exists_bounded_homogeneous_reduction) ^ 2 := fun β h => by
    rw [FiniteFieldFamily.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.level_seven_fiber_relations, β ∈ S.filtration_data_of_injective_cast := fun β h => (mem_filter.1 h).1
  have hf := fun β h => h_le_8549 β (hn β h) ((h_arg_5286 submodule_valuation_law β (hn β h)).2 h).1
  have hfe := fun β h => ((h_arg_5286 submodule_valuation_law β (hn β h)).2 h).2
  have one : ∀ β ∈ S.level_seven_fiber_relations, ∃ q ∈ U, ∀ γ ∈ S.filtration_data_of_injective_cast, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := hF L _ (S.X i) (S.component_divisor i) (h_loc_24894 i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := exists_character_of_lie_compatibility i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.component_divisor i Q = 1 from h1]
      · rcases h_loc_24894 i Q with c | c <;> simp [c, h]) y mixed_anticommutator_eq_scaled_delta
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases h_loc_24894 i Q with c | c <;> simp [c, this]
  have exists_integral_commutator_expansion : ∀ β ∈ S.level_seven_fiber_relations, (∀ q ∈ U, r q (S.adj_100 β) = r q (S.adj_100 (S.nonproportional_of_distinct_unit_residues β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.filtration_data_of_injective_cast, r q γ = if γ = S.adj_100 β ∨ γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := hf β h
    have n1 := S.adjoint_mem_iff.2 (hn β h)
    have power_growth_estimate_of_le_pow := S.adjoint_mem_iff.2 a1
    have hw := (le_one_sub_inv_mul _ power_growth_estimate_of_le_pow).2 (.inr rfl)
    have d0 := (submodule_valuation_law.2 _ n1).2 (by rw [S.pointwise_refl_eq_1]; exact (mem_filter.1 h).2)
    have ne : S.adj_100 β ≠ S.adj_100 (S.nonproportional_of_distinct_unit_residues β) := fun h => a2 (S.adjoint_relation_injective_1 h).symm
    generalize S.adj_100 β = A, S.adj_100 (S.nonproportional_of_distinct_unit_residues β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := (hB L _ (S.X w') P Q ((submodule_valuation_law.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.component_divisor w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.filtration_data_of_injective_cast ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (le_one_sub_inv_mul _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at mixed_anticommutator_eq_scaled_delta
    obtain ⟨s1, s2⟩ := exists_character_of_lie_compatibility w' _ (fun _ => le_rfl) y (mixed_anticommutator_eq_scaled_delta ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ power_growth_estimate_of_le_pow
    rw [← g2 _ n1] at y2
    rw [← g2 _ power_growth_estimate_of_le_pow] at h_le_4472
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mixed_anticommutator_eq_scaled_delta.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ power_growth_estimate_of_le_pow, ← hc, smul_mul_assoc, smul_mul_assoc, P.exists_integral_fraction_of_valuation_le_one hC c r1, Q.exists_integral_fraction_of_valuation_le_one hC c r2,
        y2, h_le_4472]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((le_one_sub_inv_mul γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.monodromy_comparison_condition → L) := .pi fun β => if β ∈ S.level_seven_fiber_relations then .proj β ∘ₗ r else 0
  have gradient_eq_fderiv_sum : ∀ q β, f q β = if β ∈ S.level_seven_fiber_relations then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [gradient_eq_fderiv_sum]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have map_zeta_ratio_inv_action : ∀ β ∈ S.level_seven_fiber_relations, r q β = 0 := fun β h => by simpa [gradient_eq_fderiv_sum, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (map_zeta_ratio_inv_action _) fun h' => (m _ h).trans (map_zeta_ratio_inv_action _ ?_))
      exact by_contra fun h'' => h' ((h_arg_5286 submodule_valuation_law _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := exists_character_of_lie_compatibility i _ (fun P => by have := h_loc_24894 i P; omega) y hy
    have mul_vec_eq_zero_of_det_ne_zero := fun γ hγ => s2 γ hγ fun P _ => by have := h_loc_24894 i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (mul_vec_eq_zero_of_det_ne_zero β h).trans (mul_vec_eq_zero_of_det_ne_zero _ (S.adjoint_mem_iff.2 h)).symm⟩, funext fun β => ?_⟩
    exact (gradient_eq_fderiv_sum _ β).trans (ite_eq_right_iff.2 fun h => mul_vec_eq_zero_of_det_ne_zero β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.has_100 S.pos.some).field_identity_eq
    have e1 : ∑ β ∈ S.level_seven_fiber_relations, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [gradient_eq_fderiv_sum, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.level_seven_fiber_relations, r q β • Pi.single (S.nonproportional_of_distinct_unit_residues β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.nonproportional_of_distinct_unit_residues S.nonproportional_of_distinct_unit_residues hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (exists_integral_commutator_expansion β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨bracket_quadratic_form_le, u1, r1⟩ := one β h
    obtain ⟨definable_formula_exists_arrays, mem_subfield_of_algebraic_sequence, r2⟩ := one _ (hfe β h)
    obtain ⟨eva_104, triple_sub_one_mul_eq_zero, add_le_mul_add_div⟩ := (exists_integral_commutator_expansion β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.monodromy_comparison_condition, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨bracket_quadratic_form_le + definable_formula_exists_arrays + eva_104, (sec _).2 ⟨add_mem (add_mem u1 mem_subfield_of_algebraic_sequence) triple_sub_one_mul_eq_zero, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.adjoint_mem_iff.2 hγ
      have ope_100 : ∀ A, S.adj_100 γ = A ↔ γ = S.adj_100 A := fun A => S.adjoint_involutive.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, add_le_mul_add_div _ hγ, r1 _ h', r2 _ h', add_le_mul_add_div _ h', ope_100, S.pointwise_refl_eq_1,
        sp _ _ _ ne, sp _ _ _ (S.adjoint_relation_injective_1.ne ne)]
      ring
    · rw [gradient_eq_fderiv_sum]
      split_ifs with hγ
      · have def_101 : γ ≠ S.adj_100 β := fun e => (h_arg_5286 submodule_valuation_law β (hn β h)).1.1 h (e ▸ hγ)
        have ist_100 : γ ≠ S.adj_100 (S.nonproportional_of_distinct_unit_residues β) := fun e => (h_arg_5286 submodule_valuation_law _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), add_le_mul_add_div _ (hn _ hγ), def_101, ist_100, Pi.single_apply]
        congr!
      · have def_101 : γ ≠ β := fun e => hγ (e ▸ h)
        have ist_100 : γ ≠ S.nonproportional_of_distinct_unit_residues β := fun e => hγ (e ▸ hfe β h)
        simp [def_101, ist_100]
  · have symmetric_shear_conjugation := (submodule_valuation_law.1 i).2 hi
    rw [FiniteFieldFamily.d, CartierDivisor.support_partial_degree_add, hC.algebraic_extension_condition_2, symmetric_shear_conjugation] at hi
    rw [weighted_sum_on_count_fibre, Frame.R, hC.field_algebra_compatibility _ _ _ (by rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2, symmetric_shear_conjugation]; omega),
      Submodule.map_bot]

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
