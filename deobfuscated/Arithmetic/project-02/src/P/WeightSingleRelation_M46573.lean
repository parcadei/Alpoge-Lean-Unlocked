import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem regular_mul_uniformizer_pow (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hP : polynomial_extension_condition_13)
    {A : CartierDivisor k F} {P : Place_1 k F} {f : F} (hf : f ∈ galois_double_theta_translate k (A + Finsupp.single P 1)) :
    P.finrank_le_sum_local_contributions 0 (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) := by
  have h := (hI k F _ f).mp hf P
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · exact Or.inl (by simp [eq_zero_of_rat_mul_integral])
  have ht := P.homogeneous_reduction_ne_zero hP
  right
  rw [hM k F P _ _ eq_zero_of_rat_mul_integral (zpow_ne_zero _ ht), P.valuation_exponent_zpow_1 hM ht, P.rec_101 hP]
  rcases h with h | h
  · exact absurd h eq_zero_of_rat_mul_integral
  · linarith

private theorem mem_divisor_space_of_local_bound (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hP : polynomial_extension_condition_13)
    {A : CartierDivisor k F} {P : Place_1 k F} {f : F} (hf : f ∈ galois_double_theta_translate k (A + Finsupp.single P 1))
    (bounded_field_representation_one : P.finrank_le_sum_local_contributions 1 (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1))) : f ∈ galois_double_theta_translate k A := by
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · rw [eq_zero_of_rat_mul_integral]
    exact Submodule.zero_mem _
  rw [hI k F]
  intro Q
  by_cases hQ : Q = P
  · subst hQ
    have ht := Q.homogeneous_reduction_ne_zero hP
    right
    rcases bounded_field_representation_one with h | h
    · exact absurd h (mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero _ ht))
    rw [hM k F Q _ _ eq_zero_of_rat_mul_integral (zpow_ne_zero _ ht), Q.valuation_exponent_zpow_1 hM ht, Q.rec_101 hP] at h
    linarith
  · have h := (hI k F _ f).mp hf Q
    simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
      add_zero] using h

private theorem divisor_space_add_point_le_sup_span (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) (A : CartierDivisor k F) (P : Place_1 k F) :
    ∃ g : F, galois_double_theta_translate k (A + Finsupp.single P 1) ≤ galois_double_theta_translate k A ⊔ Submodule.span k {g} := by
  by_cases hg : ∃ g ∈ galois_double_theta_translate k (A + Finsupp.single P 1), g ∉ galois_double_theta_translate k A
  · obtain ⟨g, h_mem_2490, hgA⟩ := hg
    refine ⟨g, fun f hf => ?_⟩
    have hb : P.val (g * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) ≠ 0 := by
      intro h0
      apply hgA
      apply mem_divisor_space_of_local_bound hI hM hP h_mem_2490
      simpa [h0] using P.sub_residue_mem_next hV (regular_mul_uniformizer_pow hI hM hP h_mem_2490)
    set c := P.val (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) / P.val (g * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) with hc
    have hfc : f - c • g ∈ galois_double_theta_translate k A := by
      apply mem_divisor_space_of_local_bound hI hM hP (Submodule.sub_mem _ hf (Submodule.smul_mem _ c h_mem_2490))
      have hcb : c * P.val (g * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) = P.val (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1)) :=
        div_mul_cancel₀ _ hb
      have e : (f - c • g) * P.exists_bounded_homogeneous_reduction ^ (A P + 1) =
          (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1) - algebraMap k F (P.val (f * P.exists_bounded_homogeneous_reduction ^ (A P + 1)))) -
            algebraMap k F c * (g * P.exists_bounded_homogeneous_reduction ^ (A P + 1) -
              algebraMap k F (P.val (g * P.exists_bounded_homogeneous_reduction ^ (A P + 1)))) := by
        rw [Algebra.smul_def, ← hcb, map_mul]
        ring
      rw [e]
      refine P.local_bound_sub hM hA (P.sub_residue_mem_next hV (regular_mul_uniformizer_pow hI hM hP hf)) ?_
      have h := P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (P.sub_residue_mem_next hV (regular_mul_uniformizer_pow hI hM hP h_mem_2490))
      rwa [zero_add] at h
    have hsplit : f = (f - c • g) + c • g := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hfc (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  · simp only [not_exists, not_and, not_not] at hg
    exact ⟨0, fun f hf => Submodule.mem_sup_left (hg f hf)⟩

private theorem finite_dimensional_divisor_space_add_point (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) (A : CartierDivisor k F) (P : Place_1 k F)
    [FiniteDimensional k (galois_double_theta_translate k A)] :
    FiniteDimensional k (galois_double_theta_translate k (A + Finsupp.single P 1)) ∧
      Module.finrank k (galois_double_theta_translate k (A + Finsupp.single P 1)) ≤ Module.finrank k (galois_double_theta_translate k A) + 1 := by
  obtain ⟨g, hg⟩ := divisor_space_add_point_le_sup_span hI hM hA hC hP hV A P
  refine ⟨Submodule.finiteDimensional_of_le hg, ?_⟩
  have hlo_136 : Module.finrank k (Submodule.span k ({g} : Set F)) ≤ 1 := by
    simpa using finrank_span_le_card (R := k) ({g} : Set F)
  calc Module.finrank k (galois_double_theta_translate k (A + Finsupp.single P 1))
      ≤ Module.finrank k (galois_double_theta_translate k A ⊔ Submodule.span k {g} : Submodule k F) :=
        Submodule.finrank_mono hg
    _ ≤ Module.finrank k (galois_double_theta_translate k A) + Module.finrank k (Submodule.span k ({g} : Set F)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank k (galois_double_theta_translate k A) + 1 := by omega

omit [IsCurveFunctionField k F] in
private theorem degree_nonneg_of_effective_2 {D : CartierDivisor k F} (hD : 0 ≤ D) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp hD P

omit [IsCurveFunctionField k F] in
private theorem effective_degree_zero_eq_zero {D : CartierDivisor k F} (hD : 0 ≤ D)
    (exists_weighted_homogeneous_monic_relation : D.finrank_adjoin_le_card_of_galois_labels = 0) : D = 0 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum at exists_weighted_homogeneous_monic_relation
  have house_zero_2 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ =>
    (by simpa using Finsupp.le_def.mp hD P : (0 : ℤ) ≤ D P)).mp exists_weighted_homogeneous_monic_relation
  ext P
  by_cases hP : P ∈ D.support
  · simpa using house_zero_2 P hP
  · simpa using hP

omit [IsCurveFunctionField k F] in
private theorem weight_single_relation (P : Place_1 k F) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (1 : ℤ) : CartierDivisor k F) = 1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_single_index rfl]

omit [IsCurveFunctionField k F] in
private theorem divisor_sub_nonneg_of_le {A B : CartierDivisor k F} (hAB : A ≤ B) : 0 ≤ B - A :=
  Finsupp.le_def.mpr fun P => by
    have h := Finsupp.le_def.mp hAB P
    simp only [Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply]
    omega

private theorem finite_dimensional_divisor_space_of_degree (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) (n : ℕ) :
    ∀ A B : CartierDivisor k F, A ≤ B → (B - A).finrank_adjoin_le_card_of_galois_labels = n → FiniteDimensional k (galois_double_theta_translate k A) →
      FiniteDimensional k (galois_double_theta_translate k B) ∧
        (Module.finrank k (galois_double_theta_translate k B) : ℤ) ≤ Module.finrank k (galois_double_theta_translate k A) + n := by
  induction n with
  | zero =>
    intro A B hAB exists_weighted_homogeneous_monic_relation hfin
    have hBA : B - A = 0 :=
      effective_degree_zero_eq_zero (divisor_sub_nonneg_of_le hAB) (by simpa using exists_weighted_homogeneous_monic_relation)
    rw [sub_eq_zero.mp hBA]
    exact ⟨hfin, by simp⟩
  | succ n ih =>
    intro A B hAB exists_weighted_homogeneous_monic_relation hfin
    by_cases hBA : B = A
    · subst hBA
      exact ⟨hfin, by omega⟩
    obtain ⟨P, hlt⟩ : ∃ P, A P < B P := by
      by_contra eva_108
      simp only [not_exists, not_lt] at eva_108
      exact hBA (le_antisymm (Finsupp.le_def.mpr eva_108) hAB)
    have hnext : A + Finsupp.single P 1 ≤ B := by
      rw [Finsupp.le_def]
      intro Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hQ),
          add_zero]
        exact Finsupp.le_def.mp hAB Q
    have h_le_2070 : (B - (A + Finsupp.single P 1)).finrank_adjoin_le_card_of_galois_labels = (n : ℤ) := by
      rw [sub_add_eq_sub_sub, CartierDivisor.total_degree_aeval_le_of_affine_1, exists_weighted_homogeneous_monic_relation, weight_single_relation]
      push_cast
      ring
    obtain ⟨h_loc_13710, hrank⟩ := finite_dimensional_divisor_space_add_point hI hM hA hC hP hV A P
    obtain ⟨h_finite_40, h_arg_8803⟩ := ih _ B hnext h_le_2070 h_loc_13710
    exact ⟨h_finite_40, by push_cast; omega⟩

theorem valuation_extension_criterion_16 : intermediate_valuation_condition_30 := by
  intro hI hM hA hC h_arg_5585 hP hV hN
  have hchain : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
      (A B : CartierDivisor k F), A ≤ B → FiniteDimensional k (galois_double_theta_translate k A) →
        FiniteDimensional k (galois_double_theta_translate k B) ∧
          (Module.finrank k (galois_double_theta_translate k B) : ℤ) ≤ Module.finrank k (galois_double_theta_translate k A) + (B - A).finrank_adjoin_le_card_of_galois_labels := by
    intro k F _ _ _ _ A B hAB hfin
    have h0 : 0 ≤ (B - A).finrank_adjoin_le_card_of_galois_labels := degree_nonneg_of_effective_2 (divisor_sub_nonneg_of_le hAB)
    have h := finite_dimensional_divisor_space_of_degree hI hM hA hC hP hV (B - A).finrank_adjoin_le_card_of_galois_labels.toNat A B hAB (by omega) hfin
    rwa [Int.toNat_of_nonneg h0] at h
  have hfinite : polynomial_extension_condition_10 := by
    intro k F _ _ _ _ E
    let D : CartierDivisor k F := Finsupp.mapRange (fun n : ℤ => |n|) abs_zero E
    have hD : 0 ≤ D := Finsupp.le_def.mpr fun P => by simp [D]
    have h_le_1681 : E ≤ D := Finsupp.le_def.mpr fun P => by simp [D, le_abs_self]
    have hconst : galois_double_theta_translate k (0 : CartierDivisor k F) ≤ Submodule.span k {(1 : F)} := by
      intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f fun P => by simpa using hf P
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have : FiniteDimensional k (galois_double_theta_translate k (0 : CartierDivisor k F)) :=
      Submodule.finiteDimensional_of_le hconst
    have := (hchain k F 0 D (by simpa using hD) inferInstance).1
    exact Submodule.finiteDimensional_of_le (theta_translate_mono hI h_le_1681)
  exact ⟨hfinite, fun k F _ _ _ _ A B hAB => (hchain k F A B hAB (hfinite k F A)).2⟩

end w_arith.IntermediateFieldIndependence_2
