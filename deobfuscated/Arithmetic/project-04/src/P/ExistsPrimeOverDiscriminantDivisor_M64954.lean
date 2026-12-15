import Mathlib
import P.FinitePlaceEqOneIffNotMem_M52803
import P.AdditiveValuationEqNegLog_M39547
import P.AbelianRange_M74505

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.PrimePowerArithmetic

open NumberField IsDedekindDomain

theorem pow_eq_one_iff_of_nonneg_1 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem pow_lt_one_iff_of_nonneg_1 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem pow_le_one_iff_of_pos_exponent {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem finite_place_abs_map {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (wei_121 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value wei_121 x ^ c) (p : ℕ)
    (hlo_148 : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ wei_121.asIdeal := by
  obtain ⟨_, _, _, exponential_coordinates, _, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 L w
  obtain ⟨_, _, _, submodule_criterion_eq, _, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 E wei_121
  have h1 : Core.finite_place_absolute_value w ((p : ℤ) : L) < 1 := ((exponential_coordinates (p : ℤ)).2).mp (by simpa using hlo_148)
  have h2 : Core.finite_place_absolute_value wei_121 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (pow_lt_one_iff_of_nonneg_1 (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((submodule_criterion_eq (p : ℤ)).2).mpr h2

theorem exists_prime_over_discriminant_divisor : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (rat_adjoin_element lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι τ)),
          (p : 𝓞 (IntegralLieBracketBasis ι τ)) ∈ w.asIdeal ∧ congruent_at_prime w (IntegralLieBracketBasis.left ι τ lam) (IntegralLieBracketBasis.right ι τ lam) ∧
          ∀ a : F, Core.finite_place_absolute_value w (IntegralLieBracketBasis.left ι τ a) ≤ 1 →
            Core.finite_place_absolute_value w (IntegralLieBracketBasis.right ι τ a - IntegralLieBracketBasis.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases residue_matrix_condition_6.F.height_one_place_bound F lam L ι p hp hp2 hdvd with ⟨v, h_loc_17970, wed_100⟩ | ⟨s, hs, w, hlo_148, hcong, combine_arithmetic_bounds⟩
  · left
    obtain ⟨wei_121, c, hc, hwc⟩ := residue_matrix_condition_6.G.dedekind_localization F L ι v
    obtain ⟨dimension_eq, _, _, _, h_le_4484, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 F wei_121
    have hp0 := finite_place_abs_map ι v wei_121 c hc hwc p h_loc_17970
    refine ⟨wei_121, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.finite_place_absolute_value wei_121 lam = 1 := (dimension_eq lam).2 hno.1
      have e2 : Core.finite_place_absolute_value wei_121 (1 - lam) = 1 := (dimension_eq _).2 hno.2
      rcases wed_100 with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (h_le_4484 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨wei_121, c, hc, hwc⟩ := residue_matrix_condition_6.G.dedekind_localization (IntegralLieBracketBasis ι τ) L (algebraMap (IntegralLieBracketBasis ι τ) L) w
    have hl : ∀ a : F, algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : IntegralLieBracketBasis ι τ, 0 ≤ Core.finite_place_absolute_value wei_121 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.right ι τ a - IntegralLieBracketBasis.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨wei_121, finite_place_abs_map _ w wei_121 c hc hwc p hlo_148, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (IntegralLieBracketBasis ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (pow_eq_one_iff_of_nonneg_1 (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (pow_eq_one_iff_of_nonneg_1 (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (IntegralLieBracketBasis ι τ) L), ← map_sub, hwc] at h
      exact (pow_eq_one_iff_of_nonneg_1 (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (pow_lt_one_iff_of_nonneg_1 (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.finite_place_absolute_value w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (pow_le_one_iff_of_pos_exponent (hnn _) hc).2 ha
      have h2 := combine_arithmetic_bounds (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (pow_lt_one_iff_of_nonneg_1 (hnn _) hc).1 h2

end residue_matrix_condition_6.F.PrimePowerArithmetic
