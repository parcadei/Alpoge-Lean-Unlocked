module

public import P.ConstantSquareCornerBounds_M88703
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ValuationDataSum_M91647

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace UltrafilterMeasure

theorem padic_coefficient_uncurry {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    padic_coefficient_condition fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem uniformization_of_bijective_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ}
    {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact uniformization_comp_1 (uniform_fibers_of_equiv (Equiv.ofBijective _ hbij)) _ h_le_5470

end UltrafilterMeasure

theorem indexed_action_comparison {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → Inv_100 w Γ} {y : Fin k → Inv_100 w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, wit_102 (ξ v) (R / t) o) (hy : ∀ v, wit_102 (y v) (R' / t) o) :
    Le act (has_100 hν pt t R ξ) (has_100 hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X h_le_5470
  have hb := (h ⟨0, hk⟩).1
  have period_pairing_add_left_1 := UltrafilterMeasure.padic_coefficient_uncurry hb
  have h_loc_20020 := UltrafilterMeasure.uniformization_of_bijective_action hb h_le_5470
  have hA : siegel_uniformization_1 A := uniformization_comp_1 fst_satisfies_prime_condition _ h_le_5470
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set bounded_complexity_polynomial_locus : Fin k → Inv_100 w (Γ × Δ) := fun v =>
    add (exi_108 Prod.fst fst_satisfies_prime_condition (ξ v)) (exi_108 Prod.snd snd_projection_condition (y v)) with hzs
  set zs' : Fin k → Inv_100 w (Γ × Δ) := fun v =>
    add (exi_108 (fun p : Γ × Δ => act p.1 p.2) period_pairing_add_left_1 (ξ v)) (exi_108 Prod.snd snd_projection_condition (y v)) with h_arg_490
  have hN : ∀ v, SquareCornerBounds (bounded_complexity_polynomial_locus v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := SquareCornerBounds.has_100 hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht (R + R') hN (exi_114 A X) h_le_5470
  have heq : (has_100 hν pt t (R + R') zs').Y (exi_114 A X) =
      (has_100 hν pt t (R + R') bounded_complexity_polynomial_locus).Y (exi_114 (fun o => act (A o) (X o)) X) := rfl
  have h1 := FieldEventSums.siegel_family_approximation_estimate hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht hξ hy (B := A) (X := X) h_le_5470
  have h2 := FieldEventSums.siegel_family_approximation_estimate hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) h_loc_20020
  rw [heq] at hC
  have exc_101 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((has_100 hν pt t R ξ).Y A ⊞₂ (has_100 hν pt t R' y).Y X)
          ((has_100 hν pt t (R + R') bounded_complexity_polynomial_locus).Y (exi_114 A X)) +
        dist ((has_100 hν pt t (R + R') bounded_complexity_polynomial_locus).Y (exi_114 A X))
          ((has_100 hν pt t (R + R') bounded_complexity_polynomial_locus).Y (exi_114 (fun o => act (A o) (X o)) X)) +
        dist ((has_100 hν pt t (R + R') bounded_complexity_polynomial_locus).Y (exi_114 (fun o => act (A o) (X o)) X))
          ((has_100 hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (has_100 hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have spe_100 : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, spe_100]
        nlinarith

end FiniteIndexData

end ExtendedRiemannHypothesis_1
