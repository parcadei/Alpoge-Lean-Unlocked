import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_valuation_extension

theorem one_le_valuation_quotient_rank (hPl : MarkedSubalgebraFamily) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L]
    (h1 : sharp_mordell_conjecture k L) (Q : ValuationSubring L) (hQ : Over k Q) (τ : L) (h0 : τ ≠ 0)
    (hlt : Q.valuation τ < 1) : 1 ≤ finrank_quotient_eq_index k Q τ := by
  obtain ⟨-, -, -, hW⟩ := hPl k L h1
  obtain ⟨-, hb⟩ := hW Q hQ
  obtain ⟨hτ, hfd⟩ := hb τ
  have h1b : (1 : L) ∈ exists_ball_differentiable_scaled_chart k Q 1 := ((hb 1).1 1).2 le_rfl
  have := hfd h0
  unfold finrank_quotient_eq_index
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨1, h1b⟩, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, hτ, map_one]
  exact not_le.2 hlt

end field_condition_of_valuation_extension

theorem field_condition_of_valuation_extension : field_specialization_condition_4 := by
  intro hPl h_loc_10555 _ h_measurable_43 h_loc_5482 h_loc_18705 M Γ ψ hψ
  classical
  have hA : ∀ Q : ValuationSubring Γ.L, ∃ A : Subalgebra M.O M.K,
      Over M.extended_coordinate_values Q → CompatibleValuedDerivations Γ Q A := by
    intro Q
    by_cases h : Over M.extended_coordinate_values Q
    · obtain ⟨A, hA⟩ := h_measurable_43 M Γ Q h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⊥, fun h' => (h h').elim⟩
  choose A hA using hA
  have ht : ∀ Q : ValuationSubring Γ.L, ∃ t : Γ.V, Over M.extended_coordinate_values Q →
      IntegralMonicRelation ψ (A Q) t.1 ∧ Γ.V.valuation t.1 = 1 := by
    intro Q
    by_cases h : Over M.extended_coordinate_values Q
    · obtain ⟨⟨t, h_mem_58⟩, szp_100⟩ := h_loc_5482 M Γ Q (A Q) ψ (hA Q h) hψ
      have h1 := (szp_100 t h_mem_58).1
      exact ⟨⟨t, (Γ.V.valuation_le_one_iff t).1 h1.le⟩, fun _ => ⟨h_mem_58, h1⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose t ht using ht
  have eva_108 : ∀ Q, Over M.extended_coordinate_values Q → Γ.ρ (t Q) ≠ 0 := by
    intro Q hQ
    have hu : IsUnit (t Q) := (Γ.V.valuation_eq_one_iff (t Q)).2 (ht Q hQ).2
    exact (hu.map Γ.ρ).ne_zero
  have hmem : ∀ Q, Over M.extended_coordinate_values Q → Γ.ρ (t Q) ∈ Q := by
    intro Q hQ
    have h := (hA Q hQ).image
    have : Γ.ρ (t Q) ∈ Γ.ρ '' {f : Γ.V | f.1 ∈ A Q} := ⟨t Q, (ht Q hQ).1.1, rfl⟩
    rw [h] at this
    exact this
  have h1 := (h_loc_10555 M Γ).2.1
  set T : Set (ValuationSubring Γ.L) :=
    {Q | Over M.extended_coordinate_values Q ∧ Q.valuation (Γ.ρ (t Q)) < 1} with h_arg_14208
  have hbound : ∀ s : Finset (ValuationSubring Γ.L), (s : Set _) ⊆ T →
      s.card ≤ Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := by
    intro s hs
    have hinj : Function.Injective fun i : s => A i.1 := by
      intro i j hij
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [← (hA i.1 (hs i.2).1).image, ← (hA j.1 (hs j.2).1).image]
      simp only at hij
      rw [hij]
    have hD := h_loc_18705 M s (fun _ => Γ) (fun i => i.1) (fun i => A i.1) ψ
      (fun i => hA i.1 (hs i.2).1) hinj hψ (fun i => t i.1) (fun i => (ht i.1 (hs i.2).1).1)
    refine le_trans ?_ hD
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        field_condition_of_valuation_extension.one_le_valuation_quotient_rank              hPl h1 i.1 (hs i.2).1 _ (eva_108 _ (hs i.2).1) (hs i.2).2
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K + 1)
    have := hbound s hs
    omega
  refine ⟨⟨A, t, hfin.toFinset, fun Q hQ => ⟨hA Q hQ, (ht Q hQ).1⟩, ?_, ?_⟩⟩
  · intro Q hQ
    exact ((Set.Finite.mem_toFinset hfin).1 hQ).1
  · intro Q hQ
    refine ⟨eva_108 Q hQ, hmem Q hQ, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩

end w_arith.SmoothCurve_1
