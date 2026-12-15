import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace valuation_subring_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem valuation_snd_le_of_mem_span (V : ValuationSubring F) (s : Set (GermExpressionBound F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem normalized_frame_valuation_bound {X : Frame Ω F} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition} {τ : Ω}
    {lam : S.monodromy_comparison_condition → Fin ρ → F} {G : S.monodromy_comparison_condition → F} {d : Finset (ValuedLinearData Ω F ρ)} (hd : NormalizedValuedFrame X M P τ lam G d)
    (β : S.monodromy_comparison_condition) (V : ValuationSubring F) (hV : ∀ a ∈ M.Pol_101 β, a ∈ V) :
    exists_combined_theta_data d V = max (V.valuation (G β * (indexed_univariate_polynomial M P β / M.gen X β)))
      (V.valuation (G β * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen X (S.adj_100 β)))) := by
  have hlo_136 := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {exists_uniform_exponent_for_matrix_coefficients X M P lam β, exists_uniform_exponent_for_matrix_coefficients X M P lam (S.adj_100 β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (indexed_univariate_polynomial M P β / M.gen X β)))
          (V.valuation (G β * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen X (S.adj_100 β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [exists_uniform_exponent_for_matrix_coefficients]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [exists_uniform_exponent_for_matrix_coefficients]) (le_max_right _ _)
  have hsg : ∀ g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V, V.valuation g.2 ≤ exists_combined_theta_data d V := by
    refine valuation_snd_le_of_mem_span V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image ValuedLinearData.g from hg)
    exact Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) hi
  rw [hlo_136] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := Submodule.subset_span (by simp [integral_and_residue_independent]; exact ⟨i, hi, rfl⟩)
    rw [hlo_136] at this
    exact valuation_snd_le_of_mem_span V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • exists_uniform_exponent_for_matrix_coefficients X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [exists_uniform_exponent_for_matrix_coefficients] using this
    · have := hsg (G β • exists_uniform_exponent_for_matrix_coefficients X M P lam (S.adj_100 β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [exists_uniform_exponent_for_matrix_coefficients] using this

theorem mem_of_sq_mem_valuation_subring (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end valuation_subring_condition

theorem intermediate_valuation_specialization_holds : intermediate_valuation_specialization := by
  intro k transcendence_basis_specialization_step hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := transcendence_basis_specialization_step.rings L Ω F t hB E.X b S M hpre
  have int_109 := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have co_mul_vec_eq_map_of_real_mul_vec := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.finite_valuation_condition_8 L Ω F t hB E.X b S M hpre
  have bounded_field_representation_one := transcendence_basis_specialization_step.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_loc_6184, -⟩, -⟩ := transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M hpre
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
  have h_mem_2455 : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P →
      exists_combined_theta_data d (comparison_valuation_ring M β) = (comparison_valuation_ring M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [valuation_subring_condition.normalized_frame_valuation_bound hd β _ (h_mem_1291 β), (hxx β h).1, (hxx β h).2, (hg1 β (ind_103 β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (to_homogeneous_elimination_data β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.adj_100 β ∈ P → comparison_valuation_ring M β ∈ (P ∪ P.image S.adj_100).image (comparison_valuation_ring M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.adj_100 β, h, S.pointwise_refl_eq_1 β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.sum_nat_abs_coeff_le β / 2, (P ∪ P.image S.adj_100).image (comparison_valuation_ring M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_loc_11731
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.Pol_101 β₀, a ∈ V := fun a ha =>
      (h_loc_11731 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have finite_family_of_valuation_bound := hd.size β₀ V hO
    have hlo_166 : exists_ring_maps_with_nilpotent_images t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := valuation_subring_condition.normalized_frame_valuation_bound hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (h_loc_12276 β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ eta_100 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.sum_nat_abs_coeff_le β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ exists_combined_theta_data d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [finite_family_of_valuation_bound, hlo_166]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (exists_combined_theta_data d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = exists_combined_theta_data d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have h_loc_5629 : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.adj_100 β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (ind_103 β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, h_loc_8341, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.adj_100 β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.adj_100 β₀, h, Or.inr (S.pointwise_refl_eq_1 β₀).symm, by rw [S.pointwise_refl_eq_1, mul_comm]; exact hw⟩
        have hl := h_loc_354 β₁ w₀ hw1
        have hlg : eta_100 (b.1 w₀) = 2 * eta_100 (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [eta_100, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc eta_100 (b.1 c₀) = M.sum_nat_abs_coeff_le β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.sum_nat_abs_coeff_le β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, h_loc_8341⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_le_5329 : M.par (S.adj_100 β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_loc_20591 := (hg1 β₀ (ind_103 β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, h_loc_20591]
        have hneg : V.valuation (G β₀ * (M.par (S.adj_100 β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.adj_100 β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have scaled_root_bound : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [valuation_aeval_le_pow _ hp]
          apply valuation_subring_condition.mem_of_sq_mem_valuation_subring
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← valuation_aeval_le_pow _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.adj_100 β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (scaled_root_bound _ _ hp0 hw hle) _
            _ = _ := (h_loc_5629 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.adj_100 β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (scaled_root_bound _ _ h_le_5329 (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (h_loc_5629 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, eta_100, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := h_loc_5629 (indexed_univariate_polynomial M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq tan_101 hqV
    have := int_109 ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) tan_101 fun β h => by
      have h_loc_20591 := (hg1 β (ind_103 β h)).1
      refine ⟨mul_ne_zero (hG.exists_finite_bihomogeneous_relations.ne β) (inv_ne_zero (h_loc_12276 β)), ?_, fun y hy => ?_, ?_⟩
      · rw [h_loc_20591, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_loc_12276 β))]
        exact h_mem_730 β _ (hG.exists_finite_bihomogeneous_relations.adj_100 β)
      · rw [k.has_100.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ (hG.exists_finite_bihomogeneous_relations.ne β) (inv_ne_zero (h_loc_12276 β)), h_loc_4818 y β hy, h_loc_23687 y β hy]
        ring
      · rw [hqV _ (hmem β h), h_mem_2455 β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq tan_101 hqV
    have := int_109 (n : ℤ) 0 q G hq tan_101 fun β h => ⟨hG.exists_finite_bihomogeneous_relations.ne β, hG.exists_finite_bihomogeneous_relations.adj_100 β, fun y hy => h_loc_4818 y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (h_mem_1291 β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq tan_101 hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with h_arg_14208
    have adj_101 : T ≠ 0 := by
      rw [h_arg_14208]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := int_109 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq tan_101 fun β h => by
      have h_loc_20591 := (hg1 β (ind_103 β h)).1
      have h_loc_8855 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 adj_101
      refine ⟨mul_ne_zero h_loc_8855 (pow_ne_zero _ (inv_ne_zero (h_loc_12276 β))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_loc_20591, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero h_loc_8855 (pow_ne_zero _ (inv_ne_zero (h_loc_12276 β))))]
        exact h_loc_8739 β
      · have hm := k.has_100.intermediate_field_polynomial_condition_holds_6 Ω F y
        have hi := inv_ne_zero (h_loc_12276 β)
        rw [pow_succ, pow_two, hm _ _ h_loc_8855 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.has_100.field_algebra_condition Ω F y T adj_101, h_loc_23687 y β hy]
        ring
      · set V := comparison_valuation_ring M β
        have h_lt_1271 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [h_arg_14208]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_lt_1271, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_loc_12276 β)))]
        exact hC β V (h_mem_1291 β)
    simpa using this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
