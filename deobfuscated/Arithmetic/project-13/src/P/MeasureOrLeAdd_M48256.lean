import P.ResidueMeasureCondition_M94441

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition

theorem measure_or_le_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  show IntegralFieldRealization.real {ω | A ω ∨ B ω} ≤ IntegralFieldRealization.real {ω | A ω} + IntegralFieldRealization.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem finite_residue_criterion_holds : modular_observable_transfer_add_error := by
  intro σ _ _ q _ Z Z' E p π h int_109
  refine ⟨h.1, ?_⟩
  refine (FinitePrimeMeasures.event_functional_mono (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((measure_or_le_add _ _).trans (add_le_add h.2 int_109))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem finite_residue_measure_bound_2 : measure_filtration_condition := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.exi_114 (PrimeLocalAnalysis.Loc.wei_100 hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.prime_power_lift_condition_reindex g, (PrimeLocalAnalysis.frame_matrix_reindex_eq g hA).le.trans h.2⟩

theorem modular_measure_condition_holds : modular_measure_condition_2 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs int_109
  refine ⟨h.1.comp (PrimeLocalAnalysis.prime_condition_of_surjective Φ hs), ?_⟩
  refine (FinitePrimeMeasures.event_functional_mono fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun eva_108 => hcon ⟨α, eva_108⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (int_109 ω)) β)

theorem finite_residue_result : modular_observable_update_pair := by
  intro σ _ _ q _ Z E p α γ β χ h eva_108 hu
  have int_109 : ∀ ω, FinitePrimeMeasures.weighted_univariate_substitution α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (update_index_pair Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [FinitePrimeMeasures.weighted_univariate_substitution, update_index_pair]
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, update_index_pair, Function.update_apply, hδ]
  have H := modular_measure_condition_holds q Z E p (update_index_pair Z α γ β χ) _ h (FinitePrimeMeasures.weighted_substitution_surjective eva_108 hu _) int_109
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => FinitePrimeMeasures.weighted_univariate_substitution α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [FinitePrimeMeasures.weighted_univariate_substitution]
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem residue_distribution_result : residue_family_condition_3 := by
  intro σ _ _ q _ Z E' p α γ β χ eva_108 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_loc_2627 : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have int_109 : ∀ ω, FinitePrimeMeasures.weighted_univariate_substitution α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (update_index_pair Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [FinitePrimeMeasures.weighted_univariate_substitution, update_index_pair, Function.update_apply, eva_108.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [FinitePrimeMeasures.weighted_univariate_substitution, update_index_pair, Function.update_apply, hδ]
  refine ⟨fun δ ω => FinitePrimeMeasures.weighted_univariate_substitution α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    modular_measure_condition_holds q (update_index_pair Z α γ β χ) E' p Z _ h (FinitePrimeMeasures.weighted_substitution_surjective eva_108 h_loc_2627 _) int_109, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [FinitePrimeMeasures.weighted_univariate_substitution, Function.update_apply, eva_108.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [FinitePrimeMeasures.weighted_univariate_substitution, Function.update_apply, hδ]

theorem modular_measure_result : residue_estimate_condition := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact modular_measure_condition_holds q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end w_arith.E.RelationTerm
