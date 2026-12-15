module
public import P.FiniteMeasureScaleBounds_M03453
public import P.LatticePointHeightEstimate_M82320
import P.PairingResidueWeights_M05742
import P.NonnegativeFamilyBoundSmul_M33010
import P.UniformizationIntSmul_M00099
import P.InvFunApplyProjectiveLift_M51185

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

private theorem exists_fiber_coordinate (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : marked_geometric_fiber, s.exists_multiple_of_eigenvalue_mem p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩

private theorem marked_fiber_images_ne {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some x) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem projective_residue_fiber {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (projective_residue_finset v)) := by
  intro a b hab
  have eval2_smul_of_is_homogeneous : ∀ a b : Fin 3, |projective_residue_finset b - projective_residue_finset a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, projective_residue_finset b - projective_residue_finset a = 0 → a = b := by decide
  by_contra eva_108
  exact marked_fiber_images_ne hp (fun h => eva_108 (hinj a b h)) (eval2_smul_of_is_homogeneous a b) hab

open Classical in
theorem projective_residue_zero_and_exists (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i))).card = 3 ∧
      complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → marked_geometric_fiber, (∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem (P : ℕ) = v) ∧
        ∀ i, ℓ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i))) = some (projective_residue_finset i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (projective_residue_fiber h7)]
    simp
  · simp [complex_period_condition.projective_reduction_1, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) = u then some (projective_residue_finset hu.choose)
      else (exists_fiber_coordinate (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (exists_fiber_coordinate (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, projective_residue_fiber h7 hex.choose_spec]

open Classical in
theorem nonnegative_family_event_bound {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, com_125.nonnegative_function_family_bound n (g α))
    {E : characteristic_locus → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (ℓ : OnePoint (ZMod (P : ℕ)) → marked_geometric_fiber)
    (hℓ : ∀ i, ℓ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i))) = some (projective_residue_finset i)) (x : OnePoint (ZMod (P : ℕ))) :
    real_place_factor (P : ℕ) (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)))
             (complex_period_condition.extended_residue_parameter (w := w) P n projective_residue_finset (fun i => some (projective_residue_finset i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      real_place_factor (P : ℕ) (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset i)))
        (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun φ =>
          optional_residue_weight (w.sys P h7) n ((t * c) • complex_period_condition.sign_order_of_weights ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have height_bihomogeneous_le : ∀ φ, sign_order_condition_1 n (complex_period_condition.sign_order_of_weights ρ₀ g φ) := fun φ l => DiscreteScaleBounds.ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (hg (φ, l)) _
  refine PrimeMeasureEstimates_1.real_place_factor_congr_1 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v')) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) := ⟨v, rfl⟩
  have h_le_1258 : hex.choose = v := projective_residue_fiber h7 hex.choose_spec
  simp only [complex_period_condition.extended_residue_parameter]
  rw [dif_pos hex, hℓ v, h_le_1258]
  unfold complex_period_condition.marked_fiber_observable
  rw [dif_pos h7, com_125.smul_finset_sum_character]
  congr 1
  funext φ
  exact (optional_residue_weight_smul (w.sys P h7) (height_bihomogeneous_le φ) (t * c) (PrimeMeasureFilter.siegel_uniformization_section P n hE φ) _).symm

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
