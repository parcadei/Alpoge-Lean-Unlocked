import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem nonnegative_valuation_bound : inert_place_condition := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.monodromy_valuation_condition_2 b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.filtration_data_of_injective_cast → m (M.par (S.adj_100 β)) = M.v (S.adj_100 β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.valuation_sub_eq_max hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.weight_algebra_map_1,
      ← hV.ext (S.adj_100 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have mab_100 : ∀ β c m, c ≠ 0 → M.AdjointInvariantProjector b.1 β c → M.monodromy_valuation_condition_2 b.1 β c m → ∀ a ∈ M.Pol_101 β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have dot_product_singleton_words : m (M.par (S.adj_100 β)) < 1 := by
      by_cases hβ : β ∈ S.filtration_data_of_injective_cast
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.not_mem_iff_fixed.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.exists_strip_exp_power β
    have hx' := M.over_transform_iff.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.Pol_101 β, x.finrank_le_sum_local_contributions 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.valuation_algebra_map_le_one (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 r (hf.1 x hx), ?_⟩
      rw [x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.constant_regular_at_place hC.field_algebra_condition e
    rw [he, x.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hC.to_add_valuation_1 _ _ _ _ _ _ r p1) bracket_quadratic_form_le,
      x.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 r p1,
      x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) definable_formula_exists_arrays
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.adj_100 β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.weight_algebra_map_1]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le dot_product_singleton_words (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.adj_100 β → ∃ a ∈ M.Pol_101 γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, le_one_sub_inv_mul⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := mab_100 β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, le_one_sub_inv_mul⟩
  refine ⟨mab_100 β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.algebraic_field_condition_1 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := i))).exists_notMem_finset {β, S.adj_100 β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.ad_mul_vec_eq_zero_map _ _ a2.le).mpr a2, (P.place_val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := mab_100 γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.local_factor_congruence (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, val_131 ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), val_102]
    rfl

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
