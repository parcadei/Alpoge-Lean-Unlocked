module

public import P.RootWeightBounds_M47732
public import P.ExistsFiniteRationalRepresentatives_M90396
public import P.NumberFieldApproximationData_M04769
public import P.InvariantApproximationCastEq_M92972
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem rational_box_approximation_bound {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : RationalBoxApproximation w sc h η
      (fun p : Fin N₄ × (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (RationalBoxApproximation w sc h η
      (matrix_sequence_bound_1.indexed_root_certificate r fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1)
      (matrix_sequence_bound_1.indexed_exponent r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := rational_box_reindex
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := RationalBoxApproximation.exists_box_approximation_of_eq
    (P' := matrix_sequence_bound_1.indexed_root_certificate r fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem sum_rational_box_indices {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0 (matrix_sequence_bound_1.integer_scale η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0
          (matrix_sequence_bound_1.integer_scale η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀)) (l : Fin (r + 1)) => RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t' : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) => LatticeSpanningWitness.integer_scale_index η β r h₀ t') (t, l)) η r 0 (matrix_sequence_bound_1.integer_scale η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀)) (l : Fin (r + 1)) => RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t' : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) => LatticeSpanningWitness.integer_scale_index η β r h₀ t') (t, l)) η r 0 (matrix_sequence_bound_1.integer_scale η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs
