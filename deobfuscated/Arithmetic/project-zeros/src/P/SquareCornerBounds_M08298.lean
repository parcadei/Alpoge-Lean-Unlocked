module

public import P.CombineResidueFamilies_M10520
public import P.ProjCoordinateEq_M26956
public import P.FiltrationLevelOfBoundedIntegral_M13752
public import P.LocalComponentLifting_M51577
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.IntegralZeroSetBounds_M47483
public import P.SeparatedMatrixFamilyEstimate_M23622
import P.DistNormalizeLeOfZero_M88122
import P.FinitePolynomialSystemEstimate_M26091
import P.PrimePowerLiftConditionReindex_M74183
import P.UniformCriterionIffCongruent_M26108
import P.PairingSingletonEqIntegral_M94734
import P.BoundedAndZeroSmul_M44795
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.FilteredPieceLeHomogeneousImage_M33476
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.BoundedParameterSetOfLoc_M68071
import P.ArithmeticAction_M35644
import P.ResidueWeightEqSucc_M71103
import P.FiltrationSumProjection_M65838
public import P.ExistsBoundAfterMatrixMap_M75482

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData


section FixedPairDecomposition

def projective_point_matrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem projective_point_det_ne_zero (a : ℤ) : (projective_point_matrix a).det = 1 := by
  simp [projective_point_matrix, Matrix.det_fin_two]

theorem pairwise_projective_cross_products_ne_1 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => projective_point_matrix (ν v) 0 0 * projective_point_matrix (ν v') 0 1 - projective_point_matrix (ν v) 0 1 * projective_point_matrix (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [projective_point_matrix]
  omega

def lattice_point_condition {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def wei_102 {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → Inv_100 w Γ)
    (X : characteristic_locus → Γ) : weighted_atlas_transform.Data_1 w.A.M k :=
  unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) R (fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _)

def siegel_family_value {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((wei_102 hν t R z X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation

theorem scaled_siegel_family_equiv {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → Inv_100 w Γ) : Eqv (siegel_family_value hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (prime_power_lift_condition_reindex g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [siegel_family_value, wei_102]
  rw [smul_comm g, ArithmeticMatrixMeasure.separated_matrix_family_estimate]
  simp only [h]

theorem indexed_observable_projection_zero {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : (siegel_family_value hν pt t R z X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  simp only [siegel_family_value]
  rw [Mri_100.residue_weight_eq_succ, Mri_100.filtration_invariant_eq_zero (paired_integrals_unit w.A), mul_zero]

theorem indexed_observable_bounded {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : bou_100 X (siegel_family_value hν pt t R z X) :=
  (scaled_siegel_family_equiv hν pt t R z).exists_base_coordinates_of_galois_stable_line hX

def has_100 {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → Inv_100 w Γ) : Inv_100 w Γ where
  Y := siegel_family_value hν pt t R z
  eqv := scaled_siegel_family_equiv hν pt t R z
  mean := indexed_observable_projection_zero hν pt t R z
  fix := indexed_observable_bounded hν pt t R z

end FixedPairDecomposition

section h_arg_2534

variable {Γ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Θ] [Fintype scale_eq_1]

def exists_annihilator_mod_principal (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → scale_eq_1) (y : Inv_100 w Γ) : Inv_100 w Γ :=
  global_bound_of_projective_image ρ (square_corner_bounds_map ρ ψ (square_corner_bounds_map ρ φ y))

end h_arg_2534

section arithmetic_scheme_data

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem combine_coordinates_injective :
    padic_coefficient_condition fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => combine_residue_families_1 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // combine_residue_families_1 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem combine_residue_coordinates_uniform :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => combine_residue_families_1 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // combine_residue_families_1 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [combine_residue_families_1]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [combine_residue_families_1] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem residue_pair_equiv_4 (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) :
    Eqv fun V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2 := by
  intro g V hV
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := hV.comp combine_coordinates_injective
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_box_add, smul_comm, smul_local_observable g hL, y.eqv g _ hu]
  rfl

theorem residue_pair_projection_zero (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α)))
    (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : siegel_uniformization_1 V) :
    (y.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := hV.comp combine_coordinates_injective
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, y.mean _ hu, projection_coloring_eq_zero_2 _ hL, mul_zero, add_zero]

theorem residue_pair_bound (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α)))
    (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : siegel_uniformization_1 V) :
    bou_100 V (y.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) := by
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := hV.comp combine_coordinates_injective
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : bou_100 V (y.Y fun o => combine_residue_families_1 (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : bou_100 V (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) :=
    (bounded_parameter_set_of_loc hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_box_add, smul_comm, h₁ g hg, h₂ g hg]

def extend_product_family (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2
  eqv := residue_pair_equiv_4 θ y
  mean := residue_pair_projection_zero θ y
  fix := residue_pair_bound θ y

def square_corner_bounds_lift (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w (∀ α, ZMod (q α)) :=
  push (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family θ q' y))

theorem swapped_residue_pair_equiv (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) :
    Eqv fun V : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2 := by
  intro g V hV
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).2 (V o).1 := hV.comp combine_residue_coordinates_uniform
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_box_add, smul_comm, smul_local_observable g hL, y.eqv g _ hu]
  rfl

theorem swapped_residue_pair_projection_zero (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α)))
    (V : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : siegel_uniformization_1 V) :
    (y.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).2 (V o).1 := hV.comp combine_residue_coordinates_uniform
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, y.mean _ hu, projection_coloring_eq_zero_2 _ hL, mul_zero, add_zero]

theorem swapped_residue_pair_bound (ρ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α)))
    (V : characteristic_locus → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : siegel_uniformization_1 V) :
    bou_100 V (y.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) := by
  have hu : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).2 (V o).1 := hV.comp combine_residue_coordinates_uniform
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : bou_100 V (y.Y fun o => combine_residue_families_1 (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : bou_100 V (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) :=
    (bounded_parameter_set_of_loc hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_box_add, smul_comm, h₁ g hg, h₂ g hg]

def product_siegel_family_1 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => combine_residue_families_1 (V o).2 (V o).1) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2
  eqv := swapped_residue_pair_equiv ρ y
  mean := swapped_residue_pair_projection_zero ρ y
  fix := swapped_residue_pair_bound ρ y

def exists_algebraically_closed_lift (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w (∀ α, ZMod (q' α)) :=
  push (product_siegel_family_1 ρ q' y)

end arithmetic_scheme_data

section Relations

variable {Γ : Type} [Fintype Γ]

def SquareCornerBounds (y y' : Inv_100 w Γ) (e : ℝ) : Prop := ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → dist (y.Y X) (y'.Y X) ≤ e

def cartier_image_condition (y : Inv_100 w Γ) (R D o : ℝ) : Prop := ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R D o

def wit_102 (y : Inv_100 w Γ) (R o : ℝ) : Prop :=
  ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → ∃ u : w.A.M.F, filtration_level_condition u R ∧ dist u (y.Y X) ≤ o

def dist_le_of_observable_family_close (y : Inv_100 w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : characteristic_locus → Γ, siegel_uniformization_1 X → siegel_uniformization_1 X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → thi_100 (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * int_to_lex_product τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem uniform_fibers_of_equiv (e : Γ' ≃ Γ) : padic_coefficient_condition e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem snd_projection_condition : padic_coefficient_condition (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem fst_satisfies_prime_condition : padic_coefficient_condition (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem push_family_apply_1 (y : Inv_100 w (Γ × Φ)) (X : characteristic_locus → Γ) (U : characteristic_locus → Φ) (h : siegel_uniformization_1 (exi_114 X U)) :
    (push y).Y X = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X U)) :=
  siegel_family_projection_eq_filtration_map y X U h

theorem int_108 (y : Inv_100 w Γ) (X X' : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    isi_100 (y.Y X) = isi_100 (y.Y X') := by
  obtain ⟨g, hg⟩ := WeightFiltrationSplitting.eventually_uniform_local_bound hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : matrix_family_bilinear_form (g • y.Y X) (g • y.Y X) = matrix_family_bilinear_form (y.Y X) (y.Y X) := bilinear_form_smul_invariant_1 g _ _
  have hsq : ∀ x : w.A.M.F, matrix_family_bilinear_form x x = isi_100 x ^ 2 := fun x => by
    simp only [matrix_family_bilinear_form, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def specialized_height_data (y : Inv_100 w Γ) : ℝ := if h : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X then isi_100 (y.Y h.choose) else 0

theorem siegel_value_eq_of_uniformization (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) : specialized_height_data y = isi_100 (y.Y X) := by
  have hex : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X := ⟨X, hX⟩
  rw [specialized_height_data, dif_pos hex]
  exact int_108 y _ _ hex.choose_spec hX

end Laws

end FiniteIndexData

end ExtendedRiemannHypothesis_1
