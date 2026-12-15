import P.ExistsFiniteEvalExpansion_M19701
import P.AtlasInvariantUnderAdjoint_M21188

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valuation_degree_condition_holds : valuation_degree_condition_5 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with h_arg_5288
  obtain ⟨exists_continuous_polynomial_divided_difference, hdt, hdc, hlift⟩ := hE.lift
  have h_loc_5726 : exists_continuous_polynomial_divided_difference τ = 1 := by simp [h_arg_5288, hdt, hdc]
  have h_le_4907 : τ ≠ 0 := fun h => by simp [h] at h_loc_5726
  have h_ne_zero_179 : algebraMap Ω F τ ≠ 0 := by simpa using h_le_4907
  have h_mem_772 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_loc_5726, map_one]
  have h_loc_13017 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_loc_21364 : det_linear_evaluations_eq_det_mul_det E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [det_linear_evaluations_eq_det_mul_det, h_mem_772, h_loc_13017]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M hpre
  have h_loc_12276 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have co_mul_vec_eq_map_of_real_mul_vec := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.finite_valuation_condition_8 L Ω F t hB E.X b S M hpre
  have hbase : det_linear_evaluations_eq_det_mul_det E.a E.X.D (algebraMap Ω F τ) ∈ padic_power_estimate E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨h_loc_21364 ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.filtration_data_of_injective_cast := hP.sub hβ
    have h_mem_1667 : S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
      simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.pointwise_refl_eq_1] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [AnalyticLocalSection.gen, hn]
    have hgy : M.gen E.X (S.adj_100 β) = M.par (S.adj_100 β) / E.X.D (M.par (S.adj_100 β)) := by simp [AnalyticLocalSection.gen, h_mem_1667]
    have h_loc_20591 := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.adj_100 β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hne_103 : E.X.D (M.par β) ≠ 0 := fun h => h_loc_12276 β (by rw [hgx, h, div_zero])
    have hlo_117 : E.X.D (M.par (S.adj_100 β)) ≠ 0 := fun h => h_loc_12276 (S.adj_100 β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.adj_100 β)) + M.par (S.adj_100 β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.adj_100 β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.adj_100 β))) := by
      simp only [hF.jump_1 β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have coefficient_norm_4 := hc.lift β
    have hL2 := hc.lift (S.adj_100 β)
    have h_mem_1530 : M.par (S.adj_100 β) ∈ M.Pol_101 β := M.atlas_invariant_under_adjoint β ▸ (hpre.par (S.adj_100 β)).1
    have hK := hc.keep β _ h_mem_1530
    rw [hA', h_loc_20591] at hL2
    have v1 := coefficient_norm_4.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have valuation_bound_of_total_degree : M.v (S.adj_100 β).1 (M.par (S.adj_100 β)) = 1 := (co_mul_vec_eq_map_of_real_mul_vec (S.adj_100 β)).2.2.1
    have local_valuation_transfer_of_variable_family : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.adj_100 β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.adj_100 β))) -
            E.a (M.par (S.adj_100 β)) / E.X.D (M.par (S.adj_100 β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.adj_100 β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.adj_100 β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.adj_100 β)) / E.X.D (M.par (S.adj_100 β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.adj_100 β).1, local_valuation_transfer_of_variable_family]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, valuation_bound_of_total_degree, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with valuation_test_element
    have hg0 : g ≠ 0 := h_loc_12276 β
    set T : Submodule V (F × F) := Submodule.span V (padic_power_estimate E d) with hT
    have h_exists_184 : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • det_linear_evaluations_eq_det_mul_det E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, h_arg_3752⟩ := hd.base
      have := h_exists_184 _ ⟨j, hj, h_arg_3752⟩ z hz
      convert this using 1
      rw [h_loc_21364]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.filtration_data_of_injective_cast
      · have hgen : g = p / E.X.D p := by simp [hgd, AnalyticLocalSection.gen, hn, hp]
        rcases valuation_subring_of_trace_realization.normalized_pair_eq_derivative_or_zero E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, h_arg_3752⟩ := hd.node β hn
          simpa using h_exists_184 _ ⟨j, hj, h_arg_3752⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, h_mem_1838, h_loc_5542, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ h_mem_1838)
        have h_le_170 : j.φ ≠ 0 := fun h => h_loc_5542 (by simp [h])
        rw [valuation_subring_of_trace_realization.normalized_pair_derivative_formula E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_ne_zero_179 h_le_170 h_loc_5542
          (Algebra.smul_def _ _)]
        refine T.sub_mem (h_exists_184 _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ h_mem_1838) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have hlo_150 : lie_representation_of_adjoint_generation E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [lie_representation_of_adjoint_generation, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [valuation_test_element]
        field_simp
      · field_simp
    rw [hlo_150]
    exact smul_mem_of_mem_span g (fun s hs => exists_finite_eval_expansion g hs) hX

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
