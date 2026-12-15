import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

theorem valued_extension_auxiliary_condition_holds : valued_extension_auxiliary_condition := by
  intro cl hI hP hL hR hK hE hIn height_bound hPl finite_point_modification L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ exists_integral_tuple_nonvanishing
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ is_valid_search_procedure b v z := fun z hz =>
    hL L Ω F b hb z (transcendental_of_ne_constants hz) (cl.divisor_degree_1 Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (scaled_ball_mean_le_integral X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [scaled_ball_mean_le_integral, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, wed_100⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => height_bound L Ω F b hb X.x B p (v i) hp hx ((wed_100 _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => scaled_ball_mean_le_integral X.x (π i).1 (π i).2) inj hg
  have full : is_valid_search_procedure b V.v (∑ π ∈ B.offDiag, pair_transform X.x p π) := fun w => (wed_100 w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (pair_transform X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, exists_integral_tuple_nonvanishing, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨height_bound L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [ResidueValuationFamily.EquivariantDomainMap, (hV.residue_sum_smul_2 _ _ (int β.1)).1]
  exact β.2.local_bound_sum cl.to_add_valuation_1 _ _ _ (finite_point_modification L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
