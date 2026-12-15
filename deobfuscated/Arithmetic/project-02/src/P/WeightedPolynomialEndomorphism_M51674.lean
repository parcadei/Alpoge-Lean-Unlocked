import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem weighted_polynomial_endomorphism : polynomial_valuation_condition_17 := by
  intro hc hK hSK analytic_condition_12 k F _ _ _ _ X hg Q
  have hM := hc.intermediate_field_polynomial_condition_holds_6
  have hA := hc.to_add_valuation_1
  have hC := hc.field_algebra_condition
  have hV := hc.field_extension_condition_31
  have hK0 : ∀ P', Q.four_term_relation P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : Place_1 Q.Φ Q.G, Q.residue_action_compatible Δ₁ → Q.residue_action_compatible Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra eva_108
    have hm₁ : ∀ f, Δ₁.finrank_le_sum_local_contributions 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.finrank_le_sum_local_contributions 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : CartierDivisor Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Q.Φ Q.G := by rw [Q.integral_basis_comparison]; exact_mod_cast hg
    have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry Q.Φ Q.G : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels := by
      rw [hE, total_degree_aeval_le_of_affine_1, galois_rank_mul, weight_single_1, hc.algebraic_extension_condition_2 _ _ Q.Y]
      linarith
    obtain ⟨q, h_loc_22238, tan_101, h_loc_22326⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 exists_weighted_homogeneous_monic_relation Δ₁
    have h_loc_11752 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have h_loc_9427 : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne eva_108]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine theta_translate_mono hc.algebraic_extension_condition_1 ?_ h_loc_22238
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(analytic_condition_12 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have commutator_of_weight_vector : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.finrank_le_sum_local_contributions 0 g ∧ Δ₂.finrank_le_sum_local_contributions 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.constant_mem_and_eval hM hA hC hV 0
        have e₂ := Δ₂.constant_mem_and_eval hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.local_contribution_bound_zero 0, Δ₂.local_contribution_bound_zero 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.has_value_at_add hM hA hC hV hx.1 hy.1, Δ₂.has_value_at_add hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.constant_regular_at_place hC c
        have g₂ := Δ₂.constant_regular_at_place hC c
        refine ⟨by simpa using Δ₁.place_bound_const_mul hM g₁ hx.1, by simpa using Δ₂.place_bound_const_mul hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.residue_congr_mul hM hA hC hV g₁ hx.1, Δ₂.residue_congr_mul hM hA hC hV g₂ hx.2.1, Δ₁.constant_mem_and_eval hM hA hC hV,
          Δ₂.constant_mem_and_eval hM hA hC hV, hx.2.2]
    have key := commutator_of_weight_vector q hq3
    have has_independent_restrictions := (hc.algebraic_extension_condition_1 _ _ E q).1 h_loc_22238
    have h2 : Δ₂.finrank_le_sum_local_contributions 1 q := by have := has_independent_restrictions Δ₂; rwa [h_loc_11752, neg_neg] at this
    have polynomial_span_condition_holds : Δ₂.val q = 0 := Δ₂.transfer_of_surjective_reindexing hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.sub_residue_mem_next hV key.1
    rw [key.2.2, polynomial_span_condition_holds, map_zero, sub_zero, Δ₁.filtration_iff_le_valuation tan_101] at h1
    rw [h_loc_9427, add_zero] at h_loc_22326
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let eval_sum_eq_zero_map : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have exi_115 : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker eval_sum_eq_zero_map ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h_iff_13 : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, exi_115, exi_115, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have h_le_4432 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (h_iff_13 (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have h_loc_13642 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (h_iff_13 (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have eva_108 : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : Place_1 Q.Φ Q.G := ⟨B, h_loc_13642, eva_108⟩
  have h_mem_327 : ∀ x ∈ B.nonunits, Δ.finrank_le_sum_local_contributions 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.valuation_pow_degree_le_of_total_degree_le x := (Δ.filtration_iff_le_valuation hx0).1 ((hc.field_algebra_condition_4 _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.valuation_pow_degree_le_of_total_degree_le x⁻¹ = 0 := by rw [Δ.valuation_exponent_inv_3 hM hx0]; omega
    exact hinv ((hc.field_algebra_condition_4 _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.residue_action_compatible Δ := by
    refine ⟨fun f => (hc.field_algebra_condition_4 _ _ Δ (Q.j f)).1 (h_le_4432 f), fun f => Δ.transfer_of_surjective_reindexing hM hA hC hV (h_mem_327 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
