import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finite_dimensional_of_bounded {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} (h : is_bounded_subspace ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨_, N, r, e, hs, _⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem finrank_map_add_inf_ker {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
    [Module Ω V'] (g : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map g) + finrank Ω ↥(W ⊓ LinearMap.ker g) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem weighted_subspace_height_bot_1 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] (hd : ValuedSubspaceLaws L t V V V) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} (h : is_bounded_subspace ν ⊥) :
    weighted_subspace_height ν ⊥ = 0 := by
  obtain ⟨h1, h2⟩ := hd.derivation_ratio_eq_shift ν 0 ⊥ h
  rw [Submodule.map_bot, bot_inf_eq, sub_self] at h2
  rw [← h2]
  refine weighted_subspace_height_congr fun b v wed_100 => ?_
  rw [(Submodule.mem_bot Ω).mp wed_100, lattice_embedding_zero (h.1 b)]
  exact (lattice_embedding_zero ((Submodule.map_bot (0 : V →ₗ[Ω] V)) ▸ h1.1 b)).symm

theorem intermediate_field_valuation_bound_1 : valued_intermediate_field_extension := by
  intro hB L Ω _ _ _ t hx Y _ _ ν U u hU
  have hd := hB.2.degree L Ω t hx
  obtain ⟨hP, h_loc_13041⟩ := (hd Y Y Y).prod ν ν U U hU hU
  set μ : AbsoluteValueExtensionPoint L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2 with hμ
  set f : Y × Y →ₗ[Ω] Y := LinearMap.fst Ω Y Y + u ∘ₗ LinearMap.snd Ω Y Y with hf
  set K : Submodule Ω (Y × Y) := U.prod U ⊓ LinearMap.ker f with h_loc_10744
  have hK : is_bounded_subspace μ K := (hd (Y × Y) Y Y).sub μ (U.prod U) K hP inf_le_left
  obtain ⟨h2, h_loc_17252⟩ := (hd (Y × Y) Y Y).derivation_ratio_eq_shift μ f (U.prod U) hP
  obtain ⟨h0, h0d⟩ := (hd (Y × Y) Y Y).derivation_ratio_eq_shift μ (LinearMap.snd Ω Y Y) K hK
  have hKs : K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, c⟩ ⟨⟨-, hk⟩, hs⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply] at hs hk
    subst hs
    simp only [hf, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, map_zero, add_zero] at hk
    simp [hk]
  have hbot : weighted_subspace_height μ (K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y)) = 0 := by
    rw [hKs]
    exact weighted_subspace_height_bot_1 (hd (Y × Y) (Y × Y) (Y × Y)) ((hd (Y × Y) Y Y).sub μ K ⊥ hK bot_le)
  have := finite_dimensional_of_bounded hU
  have := finite_dimensional_of_bounded hP
  have := finite_dimensional_of_bounded hK
  have r1 : finrank Ω ((U.prod U).map f) + finrank Ω K = finrank Ω (U.prod U) :=
    finrank_map_add_inf_ker f (U.prod U)
  have h_loc_15892 : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (μ b) f (U.prod U)) ((U.prod U).map f) =
      weighted_subspace_height μ (U.prod U) - weighted_subspace_height μ K := h_loc_17252
  have r2 := finrank_map_add_inf_ker (LinearMap.snd Ω Y Y) K
  rw [hKs, finrank_bot] at r2
  have add_le_mul_add_div : finrank Ω (U.prod U) = finrank Ω U + finrank Ω U := by
    rw [(Submodule.prodEquiv U U).finrank_eq, Module.finrank_prod]
  refine ⟨fun b => exists_factor_cyclic_quotient (μ b) (LinearMap.snd Ω Y Y) K, fun b => exists_factor_cyclic_quotient (μ b) f (U.prod U),
    K.map (LinearMap.snd Ω Y Y), (U.prod U).map f, h0, h2, by omega, by linarith, ?_, ?_⟩
  · intro b φ hφ h1
    obtain ⟨p, h_loc_21698, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).period_pair_map (μ b) (LinearMap.snd Ω Y Y) K (hK.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨⟨hp1, hp2⟩, hpk⟩ := h_loc_21698
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    simp only [LinearMap.snd_apply] at hps
    subst hps
    have hu : u p.2 = (-1 : Ω) • p.1 := by
      have : p.1 + u p.2 = 0 := hpk
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨hp2, hn.2, hu ▸ U.smul_mem _ hp1, ?_⟩
    rw [hu, period_pair_smul_1 (hU.1 b) _ hp1, Valuation.map_neg, Valuation.map_one, one_mul]
    exact hn.1
  · intro b φ hφ h1
    obtain ⟨p, h_loc_21698, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).period_pair_map (μ b) f (U.prod U) (hP.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨hp1, hp2⟩ := h_loc_21698
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    exact ⟨p.1, hp1, p.2, hp2, hn.1, hn.2, hps.symm⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
