module
public import P.AevalMap_M47820
public import P.IterateLeMajorant_M64495

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1


open valued_point_condition in
theorem valued_point_condition_holds : valued_point_condition := by
  intro hAC hIS G G' blo_104 hT hRS h_loc_4848 h_mem_603 analytic_polynomial_condition_13 S g θ hS K₀ _ _ _ _ Z h_loc_18639 ζ T₀ int_109 h_loc_8499 Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, h_arg_355, trace_bound_of_entry_bounds⟩ :=
    homogeneous_chart_extension_bound hAC hIS blo_104 hT hRS h_loc_4848 h_mem_603 S g θ hS K₀ Z h_loc_18639 ζ T₀ int_109 h_loc_8499 Ω C P o ξ Γ
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => self_le_of_prime_power_window_1 blo_104.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (Nat.zero_le 3) g
  obtain ⟨N, s, distinguished_filtration, hN, hs, hcov⟩ :=
    analytic_polynomial_condition_13 S (G^[3] g) θ (marked_coordinate_relation hg3 hS) K₀ Z h_loc_18639 ζ T₀ (point_coordinate_condition_mono hg3 int_109) h_loc_8499 q hqb h_arg_355
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ (s j))).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => trace_bound_of_entry_bounds (s j) (distinguished_filtration j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn h_ne_zero_496 hy hyS h_mem_1263 h_mem_1530 using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, h_ne_zero_496 _, hy _, hyS _, h_mem_1263 _⟩, fun O hE h_mem_1303 => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ iterate_le_majorant blo_104 (by have := iterate_growth_absorb_linear blo_104.1 g; omega))))
  · obtain ⟨j, hj⟩ := base_change_valuation_compatibility S P ξ Γ.is_unit_of_invertible_change O hE h_mem_1303 s h_loc_18639 q hcov
    have h_mem_362 : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, h_mem_362⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact h_mem_1530 ⟨j, h_mem_362⟩ O hE hj

end Corollaries_1.LogCotangent_1
