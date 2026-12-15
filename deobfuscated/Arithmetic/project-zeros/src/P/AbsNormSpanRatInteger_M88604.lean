module

public import P.CharacterOrder_M51632
public import P.ProdPowZpow_M82622
public import P.IdealGaloisPairsAtPrime_M29016
public import P.RiemannZetaNeZeroOfMemUnit_M47825

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField

private theorem abs_norm_span_rat_integer (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem card_rat_ideals_norm {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, blo_104⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [abs_norm_span_rat_integer] at hI blo_104
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans blo_104.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [abs_norm_span_rat_integer, map_natCast, Int.natAbs_natCast]

private theorem dedekind_zeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [card_rat_ideals_norm hn, Nat.cast_one, Pi.one_apply]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem series_ne_zero_at_half (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_monic_44 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) *
      Complex.exp (galois_series (subgroup_character_value_1 (⊤ : Subgroup Gal(M/ℚ)) 1) s)) :
    F (1 / 2) ≠ 0 := by
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    have h1 : character_order (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) = 1 := by simp [character_order]
    have h2 : subgroup_character_value_1 (⊤ : Subgroup Gal(M/ℚ)) 1 = fun _ => (1 : ℂ) := funext subgroup_character_top_one
    rw [h_monic_44 s hs, h1, pow_one, h2, ExtendedRiemannHypothesis_1.FiniteModularConfigurations.exp_galois_series_one_eq_dedekind_zeta (K := ℚ) (L := M) hs,
      dedekind_zeta_rat hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have h_le_2568 : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have exi_115 : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq h_le_2568 hU h2U exi_115
  have h_loc_2946 : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq h_loc_2946]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    com_125.riemann_zeta_ne_zero_of_mem_unit (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end ExtendedRiemannHypothesis_1.ideal_growth_bound
