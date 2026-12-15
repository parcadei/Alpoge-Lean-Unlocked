import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

open IntermediateField in
theorem valuation_condition_inv {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : valuation_tuple_condition k t) : valuation_tuple_condition k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem smul_differential_inv {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem intermediate_field_submodule_property : dedekind_field_of_graded_coefficients := by
  unfold dedekind_field_of_graded_coefficients dedekind_field_condition_7
  intro h_loc_3615 h_arg_685 h_loc_10636 h_loc_9245 h_loc_5310 differential_condition k K _ _ _ _
  have two : IsFunctionField_1 k K → FiniteDimensional k (joint_arithmetic_bounds k K) ∧
      ∀ A B : Subalgebra k K, field_coordinate_relations A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (joint_arithmetic_bounds k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := h_loc_3615 k K hF.1
    have h_loc_16547 : Transcendental k t := ht.1
    have exc_101 : t ≠ 0 := fun h => h_loc_16547 (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (joint_arithmetic_bounds k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [differential_condition k K hF.1 t s ht, differential_condition k K hF.1 t⁻¹ _ (valuation_condition_inv ht)]
      simp only [N, e, f, Submodule.mem_comap, joint_arithmetic_bounds, Submodule.mem_iInf,
        smul_differential_inv exc_101, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := h_loc_5310 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) :=
      (h_loc_9245 k K hF.1 hF t h_loc_16547).1
    let Ψ : joint_arithmetic_bounds k K ≃ₗ[k] Module.Dual k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) :=
      (e.ofSubmodules N (joint_arithmetic_bounds k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (joint_arithmetic_bounds k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (joint_arithmetic_bounds k K) = finrank k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := h_loc_10636 k K hF.1 A B _ _ hAB (h_arg_685 k K hF.1 t h_loc_16547).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, szp_100⟩ := hg
    obtain ⟨hφt, h_ne_zero_347, exi_115⟩ := szp_100 φ hφ
    have hF : IsFunctionField_1 k K := by
      refine ⟨⟨φ, hφt, h_ne_zero_347⟩, fun x hx => ?_⟩
      by_contra eva_108
      push Not at eva_108
      refine (szp_100 x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact eva_108 c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (h_arg_685 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((h_loc_9245 k K hF.1 hF φ hφt).2.and exi_115).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, h_loc_16547, -⟩ := hF.1
    have galois_valuation_estimate : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact h_loc_16547 (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := galois_valuation_estimate φ hφ
      refine ⟨hφt, (h_loc_3615 k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (h_arg_685 k K hF.1 φ hφt).1
      filter_upwards [(h_loc_9245 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end w_arith.SmoothCurve_1
