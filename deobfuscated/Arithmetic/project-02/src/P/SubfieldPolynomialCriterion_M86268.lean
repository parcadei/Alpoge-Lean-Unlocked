import P.TangentMinorCrossIdentity_M22846
import P.EvalBivariateBoxSum_M75619

namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 IntermediateField PolynomialIndependence_5

theorem subfield_polynomial_criterion : polynomial_relation_condition_14 := by
  intro L hP h_loc_22298 _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, h_loc_19712, hne_106⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := h_loc_22298 ℂ C.K C.z G n C.top hG h_loc_19712 hne_106
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := degree_bound_of_linear_generators L hP C.z n hz D (fun m => y (true, m))
    have h3 := degree_bound_of_linear_generators L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have h_loc_16183 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have h_loc_17503 : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact h_loc_16183
    have h_le_3980 : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := tangent_minor_cross_identity L hP hj h_loc_16183 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨projection_bound_of_split_quotient, h_loc_7254⟩ := grid_evaluation_bound C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨h_arg_8331, h_loc_14963⟩ := grid_evaluation_bound C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (projection_bound_of_split_quotient b.2) (h_arg_8331 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D projection_bound_of_split_quotient) / MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D h_arg_8331)
      rw [h_loc_7254, h_loc_14963]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := tangent_minor_cross_identity L hP hj h_loc_17503 n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨projection_bound_of_split_quotient, h_loc_7254⟩ := grid_evaluation_bound C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨h_arg_8331, h_loc_14963⟩ := grid_evaluation_bound C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (projection_bound_of_split_quotient b.2) (h_arg_8331 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D projection_bound_of_split_quotient) / MvPolynomial.aeval C.z (cont_diff_and_polynomial_of_linear_generators D h_arg_8331)
      rw [h_loc_7254, h_loc_14963]; exact hfeq

end w_arith.EffectiveForm_1
