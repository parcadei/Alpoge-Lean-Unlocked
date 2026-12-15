module
public import P.ValuationEqExpNegOfOrderEq_M16539

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3

theorem valuation_field_condition_25 : log_lattice_top_form_representation := by
  intro L K _ _ _ g O T hlo_136 h_ne_126 c ω ⟨n, a, u, ha, hω⟩
  classical
  have h_loc_23701 : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := h_ne_126 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := hlo_136 _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have wed_100 : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have h_loc_17076 : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [wed_100]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [h_loc_17076, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB h_loc_24475 using fun j i => h_loc_23701 (u j i)
  have dif_105 : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (dif_105 j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [h_loc_24475, exterior_power_matrix_action, smul_smul, Finset.sum_smul]

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
