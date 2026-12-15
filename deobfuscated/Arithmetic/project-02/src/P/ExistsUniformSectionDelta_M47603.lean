import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2.Pair.SubfieldSpan

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (L : IntermediateField k F) [IsCurveFunctionField k L] [FiniteDimensional L F]

theorem exists_uniform_section_delta (hL : Bou_101) (D : CartierDivisor k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : CartierDivisor k L, 0 ≤ E₀.finrank_adjoin_le_card_of_galois_labels ∧
      (∀ P : Place_1 k L, ∃ Q : Place_1 k F, Q.rank_preserving_evaluation_bound L = P ∧ 0 < Q.exists_integral_tuple_nonvanishing L ∧
        D Q < (Q.exists_integral_tuple_nonvanishing L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.finrank_adjoin_le_card_of_galois_labels ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  classical
  choose S h_mem_1565 h_mem_2436 using fun P : Place_1 k L => hL.finite_coefficient_condition k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have stable_subspace_of_commuting_span : ∀ P : Place_1 k L, ∃ Q ∈ S P, 0 < Q.exists_integral_tuple_nonvanishing L ∧
      ∀ Q' ∈ S P, 0 < Q'.exists_integral_tuple_nonvanishing L → D Q / (Q.exists_integral_tuple_nonvanishing L : ℤ) ≤ D Q' / (Q'.exists_integral_tuple_nonvanishing L : ℤ) := by
    intro P
    have eva_108 : ((S P).filter fun Q => 0 < Q.exists_integral_tuple_nonvanishing L).Nonempty := by
      obtain ⟨Q, hQ, h_ne_zero_368⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.exists_integral_tuple_nonvanishing L) (by rw [h_mem_2436 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero h_ne_zero_368⟩⟩
    obtain ⟨Q, hQ, h_arg_7369⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.exists_integral_tuple_nonvanishing L : ℤ)) eva_108
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => h_arg_7369 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose ApproximateQuadraticForm h_arg_2816 h_arg_804 h_arg_3293 using stable_subspace_of_commuting_span
  set φ : Place_1 k L → ℤ := fun P => D (ApproximateQuadraticForm P) / ((ApproximateQuadraticForm P).exists_integral_tuple_nonvanishing L : ℤ) with hφ
  have h_le_1307 : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have h_loc_24405 : ∀ Q : Place_1 k F, (Q.exists_integral_tuple_nonvanishing L : ℤ) * φ (Q.rank_preserving_evaluation_bound L) ≤ D Q := by
    intro Q
    have h_lt_508 : Q ∈ S (Q.rank_preserving_evaluation_bound L) := (h_mem_1565 _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.exists_integral_tuple_nonvanishing L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.exists_integral_tuple_nonvanishing L : ℤ) * φ (Q.rank_preserving_evaluation_bound L) ≤ (Q.exists_integral_tuple_nonvanishing L : ℤ) * (D Q / (Q.exists_integral_tuple_nonvanishing L : ℤ)) :=
            mul_le_mul_of_nonneg_left (h_arg_3293 _ Q h_lt_508 h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (Place_1 k L) := D.support.image fun Q => Q.rank_preserving_evaluation_bound L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (ApproximateQuadraticForm P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨ApproximateQuadraticForm P, Finsupp.mem_support_iff.mpr hQ, (h_mem_1565 P (ApproximateQuadraticForm P)).mpr (h_arg_2816 P)⟩
  have exists_weighted_homogeneous_monic_relation : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.onFinset B φ hsupp : CartierDivisor k L) = ∑ P ∈ B, φ P := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [exists_weighted_homogeneous_monic_relation]
    exact Finset.sum_nonneg fun P _ => h_le_1307 P
  · intro P
    refine ⟨ApproximateQuadraticForm P, (h_mem_1565 P (ApproximateQuadraticForm P)).mpr (h_arg_2816 P), h_arg_804 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h_arg_804 P)
  · rw [exists_weighted_homogeneous_monic_relation, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.exists_integral_tuple_nonvanishing L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← h_mem_2436 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.rank_preserving_evaluation_bound L = P := (h_mem_1565 P Q).mpr hQ
          exact hb ▸ h_loc_24405 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.rank_preserving_evaluation_bound L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (h_mem_1565 P Q).mp hQ.2
          · intro Q h_lt_508 h_loc_10099
            by_contra h
            exact h_loc_10099 (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (h_mem_1565 P Q).mpr h_lt_508⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.finrank_adjoin_le_card_of_galois_labels := rfl

theorem submodule_order_bound (hL : Bou_101) (D : CartierDivisor k F) (E₀ : CartierDivisor k L)
    (hE : ∀ P : Place_1 k L, ∃ Q : Place_1 k F, Q.rank_preserving_evaluation_bound L = P ∧ 0 < Q.exists_integral_tuple_nonvanishing L ∧
      D Q < (Q.exists_integral_tuple_nonvanishing L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (h_subset_62 : ∀ v ∈ V, v ∈ L) (h_loc_10553 : V ≤ galois_double_theta_translate k D) :
    finrank k V ≤ finrank k (galois_double_theta_translate k E₀) := by
  have hmem : ∀ v (wed_100 : v ∈ V), (⟨v, h_subset_62 v wed_100⟩ : L) ∈ galois_double_theta_translate k E₀ := by
    intro v wed_100
    rw [hL.algebraic_extension_condition_1 k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, h_lt_421, group_admissibility⟩ := hE P
    have h_ne_zero_1148 : (⟨v, h_subset_62 v wed_100⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have h_loc_11950 := hL.algebra_extension_condition_1 k L F Q _ h_ne_zero_1148
    have h_loc_22464 := (hL.algebraic_extension_condition_1 k F D v).mp (h_loc_10553 wed_100) Q
    rw [Place_1.filtration_iff_le_valuation _ h0] at h_loc_22464
    change Q.valuation_pow_degree_le_of_total_degree_le v = _ at h_loc_11950
    rw [hQP] at h_loc_11950
    refine Or.inr ?_
    have hlt : (Q.exists_integral_tuple_nonvanishing L : ℤ) * (-(E₀ P) - 1) < (Q.exists_integral_tuple_nonvanishing L : ℤ) * P.valuation_pow_degree_le_of_total_degree_le ⟨v, h_subset_62 v wed_100⟩ := by
      rw [← h_loc_11950]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.field_algebra_condition_18 k L E₀
  let f : V →ₗ[k] galois_double_theta_translate k E₀ :=
    { toFun := fun v => ⟨⟨v.1, h_subset_62 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : galois_double_theta_translate k E₀ => ((x : L) : F)) h)

end w_arith.IntermediateFieldIndependence_2.Pair.SubfieldSpan
