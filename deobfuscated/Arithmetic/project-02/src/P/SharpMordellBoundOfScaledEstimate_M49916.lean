import P.PairHeightBound_M35364
import P.MonotoneChainCompleteness_M82969

noncomputable section
namespace w_arith.SmoothCurve_1
open Module NumberField

def coefficient_height_bound_2 : mordell_parameter_space := fun _ _ _ P => sInf {h | P.pair_height_bound h}

def scaled_estimate_sharp_mordell_condition : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → mordell_parameter_condition γ n coefficient_height_bound_2

def sharp_mordell_bound_for_function (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective → P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective ≤ s →
    coefficient_height_bound_2 F P ≤ (1 + 1 / (s + 1)) * P.conductor_1 + G s

theorem field_bound_of_polynomial_bound_2 (weierstrass_prime_specialization : pair_height_sharp_mordell_conjecture) (scaled_ball_mean_le_integral : sharp_mordell_reduction_1) : scaled_estimate_sharp_mordell_condition := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := weierstrass_prime_specialization γ (n - 1) (by omega) Φ.toEtaleMarkedSchemeFamily _ _ _ _ _ Φ.relative_function_field_iff_valuation_patch_cover Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := scaled_ball_mean_le_integral γ (n - 1) (by omega) Φ.toEtaleMarkedSchemeFamily _ _ _ _ _ Φ.relative_function_field_iff_valuation_patch_cover Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.pair_height_bound h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : coefficient_height_bound_2 F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ coefficient_height_bound_2 F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem sharp_mordell_bound_of_scaled_estimate {G : ℕ → ℕ} (all : MonotoneChainCompleteness) (weierstrass_prime_specialization : pair_height_sharp_mordell_conjecture) (scaled_ball_mean_le_integral : sharp_mordell_bound_condition G) :
    sharp_mordell_bound_for_function G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := weierstrass_prime_specialization _ _ hyp (Φ i).toEtaleMarkedSchemeFamily _ _ _ _ _ (Φ i).relative_function_field_iff_valuation_patch_cover (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (scaled_ball_mean_le_integral s F P deg le)

end w_arith.SmoothCurve_1
