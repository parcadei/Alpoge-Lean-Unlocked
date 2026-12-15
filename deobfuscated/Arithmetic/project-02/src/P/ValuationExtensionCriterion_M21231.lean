import P.CommonValuationCriteria_M26430
import P.AlgEquivFixesBase_M98169

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField IndependentSpans
open scoped NNReal

theorem valuation_extension_criterion_8 : common_valued_field_extension_condition := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli log_height_rat_cast_le_1 h_loc_3002
  have hML := hM L Ω t hb
  have hU := UltrametricSubmoduleNorm.ultrametric_of_period_pair h_loc_3002
  have bounded_field_representation_one : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.TranslatedFrame γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, h_loc_14037, h_loc_19729⟩ := hML.level N s
    obtain ⟨w, h_le_5601, hw⟩ := (hML.eventually_norm_sub_fderiv_le_second_variable N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, h_cont_63, -, h_lt_128, -, -, h_arg_12948⟩ := hML.inertia_action_of_finite_order N N' b w h_le_5601 hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have is_unit_of_matrix_base_change := (normal_iff_forall_map_le (K := N'.1)).mp h_loc_19729.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, h_loc_14037, h_cont_63, fun a ha => is_unit_of_matrix_base_change ⟨a, ha, rfl⟩, h_lt_128, h_arg_12948⟩
  obtain ⟨g, h_loc_11898, -, hgne, h_loc_20591⟩ :=
    ultrametric_span_estimate N b (ν b) e hU (fun U hUW y hy => exists_local_reconstruction_chart (hN Ω V V b.1) h_loc_3002 hUW hy) hli
      (fun γ hγ a => log_height_rat_cast_le_1 γ b b hγ a) bounded_field_representation_one happ r le_rfl
  have com_102 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, h_loc_1051⟩ := h_loc_3002
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := valued_family_condition.mem_span_of_valuation_tests _ hmem
    have eva_108 : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ eva_108 fun l => b.1 (a l)
    have dependent_of_height_axioms : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, h_loc_1051, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, h_loc_1051, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr dependent_of_height_axioms)]
  choose c hc using com_102
  refine ⟨g, c, h_loc_11898, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, h_loc_20591]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end w_arith.IntermediateFieldIndependence_2
