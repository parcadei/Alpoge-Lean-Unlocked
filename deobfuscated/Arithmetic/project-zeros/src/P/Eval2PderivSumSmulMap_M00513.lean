module

public import P.BoundedWeightedFamilyEstimate_M60266
public import P.CombineResidueFamilies_M10520
import P.FinitePolynomialSystemEstimate_M26091
import P.BoundedParameterSetOfLoc_M68071
import P.PrimePowerLiftConditionReindex_M74183
import P.ResidueWeightEqSucc_M71103
import P.EqZeroOfDerivationRelation_M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

section IndexedClassPresentation

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def residue_translate {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def fiber_weight_transform (v : marked_geometric_fiber) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => fiber_transform v (fun l => x (p.1, l)) p.2

def restrict_residue_prefix {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def restrict_initial_exponents (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end IndexedClassPresentation

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def siegel_family_statistic (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α)))
    (X : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1))) ⊞₂
    (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ⊞₂
      ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2)

theorem translated_fiber_transform (v : marked_geometric_fiber) :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => residue_translate a.2 (fiber_weight_transform v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // residue_translate a.2 (fiber_weight_transform v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((fiber_weight_transform v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [residue_translate]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [residue_translate] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem siegel_statistic_equivariant (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) :
    Eqv (siegel_family_statistic (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : siegel_uniformization_1 fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)) := hX.comp (translated_fiber_transform v)
  have hL : ∀ i, Loc fun o => restrict_residue_prefix i (X o).2 := fun i => hX.1.comp fun x => restrict_residue_prefix i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) =
      prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (prime_power_lift_condition_reindex g X o).2) := by
    rw [smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun i _ => smul_local_observable g (hL i)
  simp only [siegel_family_statistic]
  rw [smul_box_add, smul_box_add, hB, smul_comm, smul_local_observable g hL2, Y.eqv g _ hu]
  rfl

theorem siegel_statistic_projection_zero (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α)))
    (X : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : siegel_uniformization_1 X) :
    (siegel_family_statistic v ρ₀ Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hu : siegel_uniformization_1 fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)) := hX.comp (translated_fiber_transform v)
  have hL : ∀ i, Loc fun o => restrict_residue_prefix i (X o).2 := fun i => hX.1.comp fun x => restrict_residue_prefix i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [siegel_family_statistic]
  rw [Mri_100.filtration_sum_projection, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, Y.mean _ hu, com_125.projection_weighted_sum_eq_zero, (mem_polar_cone_of_local hL2).mul_volume_ball_le_lintegral_of_circle_average,
    Finset.sum_eq_zero fun i _ => (mem_polar_cone_of_local (hL i)).mul_volume_ball_le_lintegral_of_circle_average]
  simp

theorem siegel_statistic_bounded (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α)))
    (X : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : siegel_uniformization_1 X) :
    bou_100 X (siegel_family_statistic v ρ₀ Y X) := by
  have hu : siegel_uniformization_1 fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)) := hX.comp (translated_fiber_transform v)
  have hL : ∀ i, Loc fun o => restrict_residue_prefix i (X o).2 := fun i => hX.1.comp fun x => restrict_residue_prefix i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : bou_100 X (Y.Y fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : bou_100 X (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) := by
    intro g hg
    rw [smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun i _ => ((bounded_parameter_set_of_loc (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2) :=
    (bounded_parameter_set_of_loc hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [siegel_family_statistic]
  rw [smul_box_add, smul_box_add, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def invariant_siegel_product (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := siegel_family_statistic v ρ₀ Y
  eqv := siegel_statistic_equivariant v ρ₀ Y
  mean := siegel_statistic_projection_zero v ρ₀ Y
  fix := siegel_statistic_bounded v ρ₀ Y

variable (q') in
def eval2_pderiv_sum_smul_map (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) : Inv_100 w (∀ α, ZMod (q' α)) :=
  FiniteIndexData.push (invariant_siegel_product v ρ₀ Y)

end Entry

section h_arg_4739

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def marked_fiber_element (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) : w.A.M.F :=
  (invariant_family_of_fiber (w := w) m v T).Y X ⊞₂ ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)

theorem fiber_statistic_equivariant (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (marked_fiber_element (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [marked_fiber_element]
  rw [smul_box_add, smul_comm, smul_local_observable g hL, (invariant_family_of_fiber (w := w) m v T).eqv g X hX]
  rfl

theorem fiber_statistic_uniformization (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    (marked_fiber_element (w := w) v ρ₀ T X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [marked_fiber_element]
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, (invariant_family_of_fiber (w := w) m v T).mean X hX, (mem_polar_cone_of_local hL).mul_volume_ball_le_lintegral_of_circle_average, mul_zero, add_zero]

theorem fiber_statistic_bounded (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    bou_100 X (marked_fiber_element (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (invariant_family_of_fiber (w := w) m v T).fix X hX
  have h₂ : bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)) := (bounded_parameter_set_of_loc hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [marked_fiber_element]
  rw [smul_box_add, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def invariant_fiber_family (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : Inv_100 w Γ where
  Y := marked_fiber_element v ρ₀ T
  eqv := fiber_statistic_equivariant v ρ₀ T
  mean := fiber_statistic_uniformization v ρ₀ T
  fix := fiber_statistic_bounded v ρ₀ T

def truncate_coordinates {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end h_arg_4739

section h_arg_2932

variable {Γ Θ : Type} [Fintype Γ]

theorem scaled_valuation_equivariant (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : characteristic_locus → Γ => c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, smul_local_observable g hL]
  rfl

theorem scaled_valuation_projection_zero (c : ℝ≥0) (T : Γ → Θ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [Mri_100.residue_weight_eq_succ, (mem_polar_cone_of_local hL).mul_volume_ball_le_lintegral_of_circle_average, mul_zero]

theorem scaled_valuation_bounded (c : ℝ≥0) (T : Γ → Θ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    bou_100 X (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)) := (bounded_parameter_set_of_loc hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def invariant_siegel_family (c : ℝ≥0) (T : Γ → Θ) : Inv_100 w Γ where
  Y X := c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => T (X o)
  eqv := scaled_valuation_equivariant c T
  mean := scaled_valuation_projection_zero c T
  fix := scaled_valuation_bounded c T

end h_arg_2932

end ExtendedRiemannHypothesis_1.complex_period_condition
