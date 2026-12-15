import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem nonnegative_valuation_condition : effective_place_condition := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  choose p hp using hinv
  have h_loc_7874 : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, pri_108, h_loc_8341, hlen, hbij, h_loc_11950⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp h_loc_7874)) hp
  have wed_100 : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 pri_108
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, wed_100 i⟩, fun β => ⟨rfl, pri_108 β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * eta_100 (b.1 c) = M.sum_nat_abs_coeff_le (I.exists_integral_commutator_expansion β) at hc
  change IntegralValuationPresentation b.1 m' (M.par (I.exists_integral_commutator_expansion β) / _) at hg
  change ∀ a ∈ M.Pol_101 (I.exists_integral_commutator_expansion β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.exists_integral_commutator_expansion γ).1 (j.σ f) = M.v γ.1 f := fun γ => wed_100 γ.1
  have tr : ∀ x', M.Over x' (I.exists_integral_commutator_expansion β) → ∃ x, M.Over x β ∧ ∀ a, x'.valuation_pow_degree_le_of_total_degree_le (j.σ a) = x.valuation_pow_degree_le_of_total_degree_le a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (Place_1.place_map_bijective j).2 x'
    exact ⟨x, (h_loc_8341 x β).mp h, fun a => (hC.intermediate_algebra_condition _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.Pol_101 β, j.σ a ∈ M.Pol_101 (I.exists_integral_commutator_expansion β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← pri_108, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.exists_integral_commutator_expansion β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have deformed_anticommutator := (hv' β _).trans x0
  have cubic_parameter_bound := (h_loc_11950 β _ x0.le).trans (hM.par β).2.1
  have delta_le_initial_mul_pow_two : ∀ x', M.Over x' (I.exists_integral_commutator_expansion β) → x'.valuation_pow_degree_le_of_total_degree_le (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.exists_integral_commutator_expansion β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, deformed_anticommutator, div_one]
  have triple_sub_one_mul_eq_zero : γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.reduction_div_of_unit deformed_anticommutator.le x1, γ.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero deformed_anticommutator.le).mp deformed_anticommutator) ((hV.valuation_eq_one_iff_red_ne_zero x1.le).mp x1),
      cubic_parameter_bound, (hM.par γ).2.1, sub_self]
  have analytic_at_of_local_condition := (γ.2.value_ne_zero_iff_order_eq_zero hC ((hV.valuation_eq_one_iff_red_ne_zero u1.le).mp u1) (.inr triple_sub_one_mul_eq_zero.ge)).mpr triple_sub_one_mul_eq_zero
  have l1 := γ.2.vanishing_order_sub_value hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr triple_sub_one_mul_eq_zero.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at analytic_at_of_local_condition l1
  have lb := b.modular_multiplier_eq_one (inv_ne_zero analytic_at_of_local_condition)
  have mem_span_bounded_kernel_vectors : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero analytic_at_of_local_condition)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition mem_span_bounded_kernel_vectors, x.ord_div hC.intermediate_field_polynomial_condition_holds_6 (nz deformed_anticommutator) (nz x1), delta_le_initial_mul_pow_two x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.valuation_smul, lb, u1, one_mul]) (by
      have := γ.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (γ.2.constant_regular_at_place hC.field_algebra_condition l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analytic_at_of_local_condition, map_one, ← hV.reduction_smul_1 lb.le u1.le] at this)
  have mab_100 := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.local_section_valuation_estimate
  rw [γ.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at mab_100
  have g1 := (hg.limit_model_of_dist_div_tendsto_zero (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.valuation_eq_one_of_presentation, mul_one]
    exact mab_100)).map_smul_of_threshold_family (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ mem_span_bounded_kernel_vectors, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
