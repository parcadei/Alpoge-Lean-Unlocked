import P.ValuationRestrictionConditionHolds_M47433
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem ite_nonneg_of_imp {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem valuation_subfield_bound_1 : compatible_place_condition := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg eva_108
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, evr_100, blm_100, def_100, par_102⟩ := hBD L Ω F t hB X b S M hM β hβ h2 eva_108
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold AnalyticLocalSection.polynomial_direction_condition_1
  generalize S.nonproportional_of_distinct_unit_residues β = φ at *
  have exists_common_pullback_ring : ∀ δ ∈ S.filtration_data_of_injective_cast, M.disjoint_average_norm_dist_bounds s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.valuation_smul, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.valuation_eq_one_iff_red_ne_zero this.le).mp this
  have n1 := S.adjoint_mem_iff.mpr hβ
  have power_growth_estimate_of_le_pow := S.adjoint_mem_iff.mpr f1
  have ne : S.adj_100 φ ≠ S.adj_100 β := fun h => f2 (S.adjoint_relation_injective_1 h)
  obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.adj_100 β).1 → u i = 0) ∧
      (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (u (S.adj_100 β).1) = -1 ∧ (S.adj_100 φ).2.valuation_pow_degree_le_of_total_degree_le (u (S.adj_100 φ).1) = 1 ∧
      ∀ δ ∉ S.filtration_data_of_injective_cast, δ.1 = (S.adj_100 β).1 → δ.2.valuation_pow_degree_le_of_total_degree_le (u δ.1) = 0 := by
    clear blm_100 def_100 st lie_bracket_matrix_intertwine h2
    generalize S.adj_100 β = ψ at *
    generalize S.adj_100 φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, matrix_submodule_bound_combined, -⟩ := hC.exists_genus_zero_generator L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using matrix_submodule_bound_combined R (fun h => hR (h ▸ power_growth_estimate_of_le_pow)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.1 = (S.adj_100 β).1 → u δ.1 * M.disjoint_average_norm_dist_bounds s H δ ≠ 0 ∧ δ.2.valuation_pow_degree_le_of_total_degree_le (u δ.1 * M.disjoint_average_norm_dist_bounds s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.monodromy_comparison_condition}, γ.2.valuation_pow_degree_le_of_total_degree_le (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, Place_1.valuation_eq_exp_neg_order])
    rcases (lie_bracket_matrix_intertwine δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (exists_common_pullback_ring _ hδ), by rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (nz (by omega)) (exists_common_pullback_ring _ hδ)]; omega⟩
  let c : S.monodromy_comparison_condition → L := fun δ => δ.2.val (u δ.1 * M.disjoint_average_norm_dist_bounds s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.filtration_data_of_injective_cast (fun δ => algebraMap L _ (c (S.adj_100 δ)) / M.disjoint_average_norm_dist_bounds s H δ)
    fun δ => 1 - δ.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.adj_100 β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.filtration_data_of_injective_cast, δ.1 ≠ (S.adj_100 β).1 →
      (δ.2.finrank_le_sum_local_contributions 0 (y δ.1 * M.disjoint_average_norm_dist_bounds s H δ) ∧ δ.2.val (y δ.1 * M.disjoint_average_norm_dist_bounds s H δ) = c (S.adj_100 δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨regular_and_value_of_sub_order hC _ ?_, (regular_and_value_of_sub_order hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (hy δ hδ) (.inr (le_refl (δ.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (exists_common_pullback_ring δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.monodromy_comparison_condition, δ.1 = (S.adj_100 β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.quadruple_pair_condition {(S.adj_100 β).1} := fun γ hγ h1 h2 => S.other γ (S.mem_moved_set_iff_1.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.adj_100 β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.filtration_data_of_injective_cast.filter (·.1 = (S.adj_100 β).1) = {S.adj_100 φ, S.adj_100 β} from ?_, Finset.sum_pair ne, blm_100, def_100]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((lie_bracket_matrix_intertwine γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨power_growth_estimate_of_le_pow, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have prime_measure_eq_3 := S.adjoint_mem_iff.mpr hδ
      by_cases h1 : δ.1 = (S.adj_100 β).1
      · rw [(off _ prime_measure_eq_3 (ap δ hδ h1)).1.2, S.pointwise_refl_eq_1, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.adj_100 δ).1 = (S.adj_100 β).1
      · rw [on _ h3]
      · rw [(off _ prime_measure_eq_3 h3).1.2, S.pointwise_refl_eq_1, (off _ prime_measure_eq_3 h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (triple_sub_one_mul_eq_zero δ hδ h).ge)
  have level_seven_fiber_relations : ∀ δ ∈ S.filtration_data_of_injective_cast, (S.adj_100 δ).1 = (S.adj_100 β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.valuation_pow_degree_le_of_total_degree_le (M.red δ.1 (s δ.1 • a)) = -δ.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.adjoint_mem_iff.mpr hδ) h
    have abv_100 := h3.trans_ne (((S.adj_100 δ).2.value_ne_zero_iff_order_eq_zero hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.disjoint_average_norm_dist_bounds s H δ ≠ 0 := fun e => abv_100 ((δ.2.place_val_eq_zero_iff hC h1).mpr (.inl e))
    have h_loc_9582 := (δ.2.value_ne_zero_iff_order_eq_zero hC h7 h1).mp abv_100
    rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (left_ne_zero_of_mul h7) (exists_common_pullback_ring δ hδ), ← (a1 _).2] at h_loc_9582
    exact ⟨(hV.valuation_eq_one_iff_red_ne_zero (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := level_seven_fiber_relations β hβ rfl
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := level_seven_fiber_relations φ f1 tt
  have z : eq_zero_of_infinite_zeros_fwd_diff (M.DirectionalValuationData (S.adj_100 β).1) a = 0 := (st a _ _ p1 bracket_quadratic_form_le).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.DirectionalValuationData (S.adj_100 β).1 x → 0 ≤ x.valuation_pow_degree_le_of_total_degree_le a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.filtration_data_of_injective_cast
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.filtration_data_of_injective_cast, M.Over x δ → x.valuation_pow_degree_le_of_total_degree_le (H δ) = 0 → 0 ≤ x.valuation_pow_degree_le_of_total_degree_le a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (lie_bracket_matrix_intertwine γ hγ).mp h1 with rfl | rfl <;> rw [M.over_transform_iff] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.DirectionalValuationData (S.adj_100 β).1 x → x.valuation_pow_degree_le_of_total_degree_le a = 0 := fun x hx => by
    by_contra h
    rw [restricted_sum_eq_sum_ite _ a (hC.algebraic_relation Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => ite_nonneg_of_imp (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, val_102, s2, neg_neg], ?_⟩
  · refine x.inverse_local_contribution hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, bracket_quadratic_form_le, inv_one]
  · rw [hV.red_inv_of_valuation_one bracket_quadratic_form_le, φ.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero bracket_quadratic_form_le.le).mp bracket_quadratic_form_le)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
