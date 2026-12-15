import P.ExistsFiniteEvalExpansion_M19701
import P.NormalizedFrameValuationBound_M53484

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace has_valuation_extension

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem moment_sum {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → Place_1 Ω F → ℝ) (n : ℤ) (q : F) :
    sum_eq_zero_of_moments_eq_zero X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, sum_eq_zero_of_moments_eq_zero X (f β) n q := by
  unfold sum_eq_zero_of_moments_eq_zero
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem moment_const_mul (X : Frame Ω F) (c : ℝ) (f : Place_1 Ω F → ℝ) (n : ℤ) (q : F) :
    sum_eq_zero_of_moments_eq_zero X (fun y => c * f y) n q = c * sum_eq_zero_of_moments_eq_zero X f n q := by
  unfold sum_eq_zero_of_moments_eq_zero
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end has_valuation_extension

theorem valuation_extension_of_reduction_and_atlas : intermediate_valuation_bound_7 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, finite_family_of_valuation_bound, -⟩ := hd.padic_complex_valuation_partial_deriv
  have hpre := hP.model.pre
  have hR := o.transcendence_basis_specialization_step.rings L Ω F t hB E.X b S M hpre
  have hC := o.valued_subfield_data L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have co_mul_vec_eq_map_of_real_mul_vec := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.finite_valuation_condition_8 L Ω F t hB E.X b S M hpre
  have bounded_field_representation_one := o.transcendence_basis_specialization_step.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_loc_6184, -⟩, -⟩ := o.transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M hpre
  have h_loc_12276 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have h_loc_23687 : ∀ y β, M.Over y β → y.valuation_pow_degree_le_of_total_degree_le (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (bounded_field_representation_one _ hK0).1 y β hy
    rw [h_loc_6184] at this
    simp only [Pi.inv_apply] at this
    linarith
  have h_loc_4818 : ∀ y β, M.Over y β → y.valuation_pow_degree_le_of_total_degree_le (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (bounded_field_representation_one _ hG.exists_finite_bihomogeneous_relations).1 y β hy
    rw [hG.exists_linear_derivation_matrix] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have h_mem_730 : ∀ β, ∀ a ∈ M.Pol_101 β, -a ∈ M.Pol_101 β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have h_loc_8739 : ∀ β, (-1 : F) ∈ M.Pol_101 β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have h_mem_1291 : ∀ β, ∀ a ∈ M.Pol_101 β, a ∈ comparison_valuation_ring M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.sum_nat_abs_coeff_le β := fun β hβ => ((co_mul_vec_eq_map_of_real_mul_vec β).2.2.2 (hP.sub hβ)).1.le
  have ind_103 : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → β ∈ S.filtration_data_of_injective_cast := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.pointwise_refl_eq_1] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → indexed_univariate_polynomial M P β = M.par β ∧ indexed_univariate_polynomial M P (S.adj_100 β) = M.par (S.adj_100 β) := by
    intro β h
    have h' : S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P := by rw [S.pointwise_refl_eq_1]; exact h.symm
    exact ⟨by simp [indexed_univariate_polynomial, h], by simp only [indexed_univariate_polynomial, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.adj_100 β ∈ P) → indexed_univariate_polynomial M P β = 1 := fun β h => by simp [indexed_univariate_polynomial, h]
  have h_loc_354 : ∀ β (w₀ : Ω), M.par β * M.par (S.adj_100 β) = algebraMap Ω F w₀ → M.sum_nat_abs_coeff_le β = eta_100 (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (co_mul_vec_eq_map_of_real_mul_vec (S.adj_100 β)).2.2.1
    have h2 : M.v (S.adj_100 β).1 (M.par β) * M.v (S.adj_100 β).1 (M.par (S.adj_100 β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [AnalyticLocalSection.sum_nat_abs_coeff_le, h2]
  have to_homogeneous_elimination_data : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P →
      (comparison_valuation_ring M β).valuation (M.par (S.adj_100 β)) ≤ (comparison_valuation_ring M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (ind_103 β h)
    have h1 := (co_mul_vec_eq_map_of_real_mul_vec β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [valuation_aeval_le_pow _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.adj_100 β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.adj_100 β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.ad_mul_vec_eq_zero_map β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have h_ne_zero_912 : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (ind_103 β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have h_mem_753 : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → EtaleSolution M P β (comparison_valuation_ring M β) := by
    intro β h
    refine ⟨h_mem_1291 β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← valuation_aeval_le_pow _ (h_ne_zero_912 β h)]
    exact to_homogeneous_elimination_data β h
  have h_loc_19517 : ∀ β (V : ValuationSubring F), (∀ a ∈ M.Pol_101 β, a ∈ V) → exists_injective_matrix_extension d V = V.valuation (G β) :=
    fun β V hV => (finite_family_of_valuation_bound V).trans (hd₀.size β V hV)
  have h_le_515 : ∀ β β', β' ∈ ({β} : Finset S.monodromy_comparison_condition) ∨ S.adj_100 β' ∈ ({β} : Finset S.monodromy_comparison_condition) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.adj_100]
  have h_le_4358 : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.monodromy_comparison_condition) ∨ S.adj_100 β' ∈ ({β} : Finset S.monodromy_comparison_condition) → β' ∈ P ∨ S.adj_100 β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.monodromy_comparison_condition) ⊆ S.filtration_data_of_injective_cast := fun β hβ => by
    simpa using hP.sub hβ
  have int_109 := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.monodromy_comparison_condition → Place_1 Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.monodromy_comparison_condition) with M.Over y β', M.sum_nat_abs_coeff_le β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.sum_nat_abs_coeff_le β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have h_loc_22623 : ∀ (m : ℤ) (q : F) (a : S.monodromy_comparison_condition → ℝ), (∀ β ∈ P, sum_eq_zero_of_moments_eq_zero E.X (μ₁ β) m q ≤ a β) →
      sum_eq_zero_of_moments_eq_zero E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.sum_nat_abs_coeff_le β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, has_valuation_extension.moment_sum]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [has_valuation_extension.moment_const_mul]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → comparison_valuation_ring M β ∈ (P ∪ P.image S.adj_100).image (comparison_valuation_ring M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.adj_100 β, h, S.pointwise_refl_eq_1 β⟩)
  have exists_compatible_local_transform : ∀ β ∈ P, (k β : ℝ) * M.sum_nat_abs_coeff_le β = N * eta_100 (b.1 ω) := by
    intro β hβ
    have h := congrArg eta_100 (hk.pow β hβ).2
    simp only [eta_100, NNReal.coe_pow, Real.log_pow, AnalyticLocalSection.sum_nat_abs_coeff_le] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.sum_nat_abs_coeff_le β) = (N : ℝ) ^ 2 * (eta_100 (b.1 ω) ^ 2 / M.sum_nat_abs_coeff_le β) := by
    intro β hβ
    by_cases hl : M.sum_nat_abs_coeff_le β = 0
    · have h0 : (N : ℝ) * eta_100 (b.1 ω) = 0 := by rw [← exists_compatible_local_transform β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.sum_nat_abs_coeff_le β) = ((k β : ℝ) * M.sum_nat_abs_coeff_le β) ^ 2 / M.sum_nat_abs_coeff_le β := by field_simp
        _ = _ := by rw [exists_compatible_local_transform β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.sum_nat_abs_coeff_le β / 2, (P ∪ P.image S.adj_100).image (comparison_valuation_ring M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_loc_11731
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.Pol_101 β₀, a ∈ V := fun a ha =>
      (h_loc_11731 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have h_loc_12522 : ∀ a ∈ M.Pol_101 (S.adj_100 β₀), a ∈ V := fun a ha => hO a (M.atlas_invariant_under_adjoint β₀ ▸ ha)
    obtain ⟨β', h_arg_12216, h_loc_14065, h_loc_8341⟩ : ∃ β', (∀ a ∈ M.Pol_101 β', a ∈ V) ∧ EtaleSolution M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (indexed_univariate_polynomial M P (S.adj_100 β₀) / indexed_univariate_polynomial M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.adj_100 β₀, h_loc_12522, ⟨h_loc_12522, ?_⟩, Or.inr (S.pointwise_refl_eq_1 β₀).symm⟩
        rw [inv_div] at h
        rwa [S.pointwise_refl_eq_1]
    have hsuv := h_loc_19517 β' V h_arg_12216
    have h_le_1879 := hd.top β' V h_loc_14065
    have hlo_166 : exists_ring_maps_with_nilpotent_images t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V h_arg_12216).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (h_loc_12276 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ eta_100 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.sum_nat_abs_coeff_le β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (indexed_univariate_polynomial M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, h_le_1879, hlo_166, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (indexed_univariate_polynomial M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.adj_100 β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (ind_103 β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : eta_100 (b.1 w₀) = 2 * eta_100 (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [eta_100, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have h_loc_1086 : eta_100 (b.1 (c₁ ^ k β')) = k β' * eta_100 (b.1 c₁) := by
          simp only [map_pow, eta_100, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, h_loc_15234, hw1, val_151⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.adj_100 β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, h_loc_8341, hw, rfl⟩
          · refine ⟨S.adj_100 β', h, ?_, by rw [S.pointwise_refl_eq_1, mul_comm]; exact hw, hk.adj_100 β'⟩
            rcases h_loc_8341 with e | e
            · exact Or.inr (by rw [S.pointwise_refl_eq_1]; exact e)
            · exact Or.inl e
        have hl := h_loc_354 β₁ w₀ hw1
        calc eta_100 (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.sum_nat_abs_coeff_le β₁ / 2 := by rw [h_loc_1086, hl, hlg, val_151]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.sum_nat_abs_coeff_le  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, h_loc_15234⟩)
      · have hp0 := h_ne_zero_912 β' h
        have hle : V.valuation (M.par (S.adj_100 β')) ≤ V.valuation (M.par β') := by
          have h2 := h_loc_14065.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (valuation_aeval_le_pow _ hp0).2 h2
        have scaled_root_bound : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [valuation_aeval_le_pow _ hp0]
          apply valuation_subring_condition.mem_of_sq_mem_valuation_subring
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.adj_100 β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← valuation_aeval_le_pow _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' scaled_root_bound _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, eta_100, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq tan_101 hqV
    refine (h_loc_22623 ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.sum_nat_abs_coeff_le β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := int_109 β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) tan_101
      fun β' h => by
        have h' := h_le_4358 β hβ β' h
        have h_loc_20591 := (hg1 β' (ind_103 β' h')).1
        refine ⟨mul_ne_zero (hG.exists_finite_bihomogeneous_relations.ne β') (inv_ne_zero (h_loc_12276 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [h_loc_20591, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_loc_12276 β'))]
          exact h_mem_730 β' _ (hG.exists_finite_bihomogeneous_relations.adj_100 β')
        · rw [o.k.has_100.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ (hG.exists_finite_bihomogeneous_relations.ne β') (inv_ne_zero (h_loc_12276 β')), h_loc_4818 y β' hy, h_loc_23687 y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (h_mem_753 β' h'), (hxx β' h').1, h_le_515 β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq tan_101 hqV
    refine (h_loc_22623 (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := int_109 β hβ (n : ℤ) 0 q G hq tan_101 fun β' h =>
      have h' := h_le_4358 β hβ β' h
      ⟨hG.exists_finite_bihomogeneous_relations.ne β', hG.exists_finite_bihomogeneous_relations.adj_100 β', fun y hy => h_loc_4818 y β' hy, by
        rw [hqV _ (hmem β' h'), h_loc_19517 β' _ (h_mem_1291 β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq tan_101 hqV
    refine (h_loc_22623 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with h_arg_14208
    have adj_101 : T ≠ 0 := by
      rw [h_arg_14208]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := int_109 β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq tan_101 fun β' h => by
      have h' := h_le_4358 β hβ β' h
      have h_loc_20591 := (hg1 β' (ind_103 β' h')).1
      have h_loc_8855 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 adj_101
      refine ⟨mul_ne_zero h_loc_8855 (pow_ne_zero _ (inv_ne_zero (h_loc_12276 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_loc_20591, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero h_loc_8855 (pow_ne_zero _ (inv_ne_zero (h_loc_12276 β'))))]
        exact h_loc_8739 β'
      · have hm := o.k.has_100.intermediate_field_polynomial_condition_holds_6 Ω F y
        have hi := inv_ne_zero (h_loc_12276 β')
        rw [pow_succ, pow_two, hm _ _ h_loc_8855 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.has_100.field_algebra_condition Ω F y T adj_101, h_loc_23687 y β' hy]
        ring
      · set V := comparison_valuation_ring M β'
        have h_lt_1271 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [h_arg_14208]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_lt_1271, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_loc_12276 β')))]
        exact hC β' V (h_mem_1291 β')
    simpa [μ₁] using this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
