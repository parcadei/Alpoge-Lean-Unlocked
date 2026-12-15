module

public import P.RationalUltrascale_M24752
import P.FinitePolynomialSystemEstimate_M26091
import P.BoundedParameterSetOfLoc_M68071
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.FinsetSumCharacterCongr_M50030
import P.PrimePowerLiftConditionReindex_M74183
import P.FiltrationSumProjection_M65838
import P.ResidueWeightEqSucc_M71103
import P.EqZeroOfDerivationRelation_M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel)

structure Inv_100 (Γ : Type) [Fintype Γ] where
  Y : (characteristic_locus → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, siegel_uniformization_1 X → (Y X).mul_volume_ball_le_lintegral_of_circle_average = 0
  fix : ∀ X, siegel_uniformization_1 X → bou_100 X (Y X)

namespace Inv_100

variable {w}

section Aux

theorem padic_condition_eval {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : padic_coefficient_condition (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem siegel_uniformization_fst_of_prod_1 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ × Δ} (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => (Z o).1 :=
  siegel_uniformization_1.exists_level_three_translate (E := fun o => (Z o).1) (E' := fun o => (Z o).2) int_109

theorem uniformization_right {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ × Δ} (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => (Z o).2 :=
  siegel_uniformization_1.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) int_109

theorem bounded_parameter_add_1 {Δ : Type} {Z : characteristic_locus → Δ} {x y : w.A.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) :
    bou_100 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_add, hx g hg, hy g hg]

theorem bounded_parameter_smul_2 {Δ : Type} {Z : characteristic_locus → Δ} {x : w.A.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem bounded_parameter_set_finset_sum_1 {Δ τ : Type} {Z : characteristic_locus → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  intro g hg
  rw [smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def evaluate_siegel_family (F : ∀ α, Inv_100 w (Γ α)) (X : characteristic_locus → ∀ α, Γ α) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α

theorem eqv_evaluate_siegel_family (F : ∀ α, Inv_100 w (Γ α)) : Eqv (evaluate_siegel_family F) := by
  intro g X hX
  simp only [evaluate_siegel_family]
  rw [smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun α _ => (F α).eqv g _ (hX.comp (padic_condition_eval α))

theorem evaluation_action_eq_zero (F : ∀ α, Inv_100 w (Γ α)) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) : (evaluate_siegel_family F X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  simp only [evaluate_siegel_family]
  rw [com_125.projection_weighted_sum_eq_zero]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (padic_condition_eval α))

theorem bounded_evaluate_siegel_family (F : ∀ α, Inv_100 w (Γ α)) (X : characteristic_locus → ∀ α, Γ α) (hX : siegel_uniformization_1 X) : bou_100 X (evaluate_siegel_family F X) := by
  simp only [evaluate_siegel_family]
  exact bounded_parameter_set_finset_sum_1 _ fun α _ =>
    ((F α).fix _ (hX.comp (padic_condition_eval α))).mono fun ω ω' h => congrFun h α

def wei_100 (F : ∀ α, Inv_100 w (Γ α)) : Inv_100 w (∀ α, Γ α) where
  Y := evaluate_siegel_family F
  eqv := eqv_evaluate_siegel_family F
  mean := evaluation_action_eq_zero F
  fix := bounded_evaluate_siegel_family F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def joint_siegel_element (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) (Z : characteristic_locus → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem eqv_pair_family (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) : Eqv (joint_siegel_element ξ y) := by
  intro g Z int_109
  simp only [joint_siegel_element]
  rw [smul_box_add, ξ.eqv g _ (siegel_uniformization_fst_of_prod_1 int_109), y.eqv g _ (uniformization_right int_109)]
  rfl

theorem pair_family_action_eq_zero (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) (Z : characteristic_locus → Γ × Δ) (int_109 : siegel_uniformization_1 Z) :
    (joint_siegel_element ξ y Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  simp only [joint_siegel_element]
  rw [Mri_100.filtration_sum_projection, ξ.mean _ (siegel_uniformization_fst_of_prod_1 int_109), y.mean _ (uniformization_right int_109), add_zero]

theorem bounded_uniform_parameter (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) (Z : characteristic_locus → Γ × Δ) (int_109 : siegel_uniformization_1 Z) : bou_100 Z (joint_siegel_element ξ y Z) := by
  simp only [joint_siegel_element]
  exact bounded_parameter_add_1 ((ξ.fix _ (siegel_uniformization_fst_of_prod_1 int_109)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (uniformization_right int_109)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : Inv_100 w Γ) (y : Inv_100 w Δ) : Inv_100 w (Γ × Δ) where
  Y := joint_siegel_element ξ y
  eqv := eqv_pair_family ξ y
  mean := pair_family_action_eq_zero ξ y
  fix := bounded_uniform_parameter ξ y

end Box

section h_arg_7460

variable {Γ : Type} [Fintype Γ]

theorem eqv_smul_family (c : ℝ≥0) (ξ : Inv_100 w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem smul_projection_zero (c : ℝ≥0) (ξ : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : (c • ξ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.residue_weight_eq_succ, ξ.mean X hX, mul_zero]

theorem bounded_smul_family (c : ℝ≥0) (ξ : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : bou_100 X (c • ξ.Y X) := by
  exact bounded_parameter_smul_2 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : Inv_100 w Γ) : Inv_100 w Γ where
  Y X := c • ξ.Y X
  eqv := eqv_smul_family c ξ
  mean := smul_projection_zero c ξ
  fix := bounded_smul_family c ξ

theorem eqv_smul_valuation_matrix (c : ℝ≥0) : Eqv fun X : characteristic_locus → Γ => c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := by
  intro g X hX
  rw [smul_comm, smul_local_observable g hX.1]

theorem projection_coloring_eq_zero (c : ℝ≥0) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.residue_weight_eq_succ, (mem_polar_cone_of_local hX.1).mul_volume_ball_le_lintegral_of_circle_average, mul_zero]

theorem bounded_parameter_set_smul_matrix (c : ℝ≥0) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : bou_100 X (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
  exact bounded_parameter_smul_2 (bounded_parameter_set_of_loc hX.1) c

def differential_height_data_of_coordinates_2 (c : ℝ≥0) : Inv_100 w Γ where
  Y X := c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
  eqv := eqv_smul_valuation_matrix c
  mean := projection_coloring_eq_zero c
  fix := bounded_parameter_set_smul_matrix c

end h_arg_7460

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem eqv_precomp_family (ξ : Inv_100 w Γ) (f : Γ' → Γ) (hf : ∀ X : characteristic_locus → Γ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o)) :
    Eqv fun X : characteristic_locus → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem precomp_family_action_eq_zero (ξ : Inv_100 w Γ) (f : Γ' → Γ) (hf : ∀ X : characteristic_locus → Γ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o))
    (X : characteristic_locus → Γ') (hX : siegel_uniformization_1 X) : (ξ.Y fun o => f (X o)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  ξ.mean _ (hf X hX)

theorem bounded_precomp_family (ξ : Inv_100 w Γ) (f : Γ' → Γ) (hf : ∀ X : characteristic_locus → Γ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o))
    (X : characteristic_locus → Γ') (hX : siegel_uniformization_1 X) : bou_100 X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def exi_108 (ξ : Inv_100 w Γ) (f : Γ' → Γ) (hf : ∀ X : characteristic_locus → Γ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o)) :
    Inv_100 w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := eqv_precomp_family ξ f hf
  mean := precomp_family_action_eq_zero ξ f hf
  fix := bounded_precomp_family ξ f hf

end Comap

section h_arg_3704

variable {Γ : Type} [Fintype Γ]

theorem eqv_orthogonal_sum (ξ y : Inv_100 w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [smul_box_add, ξ.eqv g X hX, y.eqv g X hX]

theorem orthogonal_sum_action_eq_zero (ξ y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : (ξ.Y X ⊞₂ y.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.filtration_sum_projection, ξ.mean X hX, y.mean X hX, add_zero]

theorem bounded_orthogonal_sum (ξ y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : bou_100 X (ξ.Y X ⊞₂ y.Y X) := by
  exact bounded_parameter_add_1 (ξ.fix X hX) (y.fix X hX)

def combine_siegel_families (ξ y : Inv_100 w Γ) : Inv_100 w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := eqv_orthogonal_sum ξ y
  mean := orthogonal_sum_action_eq_zero ξ y
  fix := bounded_orthogonal_sum ξ y

end h_arg_3704

end Inv_100

def _root_.com_125.FlatUltrafilterModel.EquivariantApproximation.toInv_100 {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.EquivariantApproximation ω q n a R B e τ ε) : Inv_100 w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end ExtendedRiemannHypothesis_1
