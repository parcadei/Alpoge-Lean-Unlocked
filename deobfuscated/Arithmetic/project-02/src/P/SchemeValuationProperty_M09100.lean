import P.RankPreservingEvaluationBound_M15291
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open Module NumberField KaehlerDifferential SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal
open scheme_valuation_property_2
theorem scheme_valuation_property_2 : subring_valuation_principle := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, exh_100, height_linear_forms_le⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have h_loc_7169 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := rank_preserving_evaluation_bound hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((height_linear_forms_le n s).1 hs)
    (fun w => ⟨by rw [det_map_embedding]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' h_loc_7169 hD' hm τ n _).1, (height_linear_forms_le n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [det_map_embedding]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, scalar_tower_comparison]
      exact exh_100 _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [det_map_embedding] using hfin)
  simp only [det_map_embedding] at key
  have e := valued_extension_condition.absolute_value_bound_on_finset E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
