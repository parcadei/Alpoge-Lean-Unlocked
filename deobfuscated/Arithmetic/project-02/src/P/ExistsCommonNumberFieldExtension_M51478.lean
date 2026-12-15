import P.PairHeightBound_M35364
import P.MonotoneChainCompleteness_M82969

noncomputable section
namespace w_arith.SmoothCurve_1
open Module NumberField

theorem exists_common_number_field_extension {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem number_field_bound_of_curve_splitting (all : MonotoneChainCompleteness) (cmp : sharp_mordell_height_condition) (split : spectral_sharp_mordell_condition) : monotone_chain_mordell_height_condition := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : MarkedFamilyRationalFunctions) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.pair_weight_condition Ψ.s Ψ.r Ψ.k (n - 1) P v → P.residue_degree_eq_finrank_of_surjective = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : mordell_parameter_condition γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := exists_common_number_field_extension c
    obtain ⟨b', hb'⟩ := exists_common_number_field_extension c'
    refine ⟨max b b', fun F _ _ P v gen wed_100 => ?_⟩
    have e := deg Ψ F P v wed_100
    have h₁ := hc _ F P _ v gen (hw F P gen e) wed_100
    have h₂ := hc' _ F P v _ gen wed_100 (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := exists_common_number_field_extension c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen wed_100 => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v wed_100)) (hc' F P v gen wed_100))⟩

theorem growth_condition_of_sharp_mordell_bound {G : ℕ → ℕ} (all : MonotoneChainCompleteness) (weierstrass_prime_specialization : pair_height_sharp_mordell_conjecture) (scaled_ball_mean_le_integral : sharp_mordell_bound_condition G) :
    chain_growth_condition G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => weierstrass_prime_specialization γ (n - 1) (by omega) (Φ j).toEtaleMarkedSchemeFamily _ _ _ _ _ (Φ j).relative_function_field_iff_valuation_patch_cover (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := exists_common_number_field_extension c
  obtain ⟨b', hb'⟩ := exists_common_number_field_extension c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (scaled_ball_mean_le_integral s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.conductor_nonneg {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.conductor_1 := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem number_field_property_of_size_bound {G : ℕ → ℕ} (H : chain_growth_condition G) : mordell_point_bound_condition := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.conductor_nonneg]

theorem field_extension_bound_of_curve_splitting (cmp : sharp_mordell_height_condition) (split : spectral_sharp_mordell_condition) : mordell_uniformity_condition := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, relative_function_field_iff_valuation_patch_cover, -, pos, mem_valuation_subring_of_monic, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, relative_function_field_iff_valuation_patch_cover, pos, mem_valuation_subring_of_monic⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, relative_function_field_iff_valuation_patch_cover, pos, mem_valuation_subring_of_monic⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen wed_100 => ?_⟩
  have e : P.residue_degree_eq_finrank_of_surjective = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := wed_100
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, mab_100⟩ := all F P gen e
  have := abs_le.1 mab_100
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen wed_100 hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw wed_100, le_max_left c₁ c₂]⟩

end w_arith.SmoothCurve_1
