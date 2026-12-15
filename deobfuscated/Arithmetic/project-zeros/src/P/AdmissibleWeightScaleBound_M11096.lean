module

public import P.PrimeResidueTransform_M13618
public import P.UniformizationIntSmul_M00099

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMembership

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17
open Ari_102.Pri_101 Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureFilter

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem admissible_weight_scale_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, nonnegative_function_family_bound sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A))
    (P : Nat.Primes) (h_loc_14536 : P ∈ sc.ω.S)
    (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 E)
    (h_loc_16937 : ∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    dist ((w.core P).exi_102 (filtration_level_condition_bounded_filtration_map X (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A)))
      ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
  set t := fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v with ht
  set p := prime_residue_transform (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_arg_9421
  have hA : siegel_uniformization_1 A := FiniteMeasureModels.uniformization_right h_loc_12507
  have hX : Loc X := h_loc_12507.1.comp Prod.fst
  have h_le_5470 : Indep A X := (siegel_uniformization_1.alg_100 h_loc_12507).symm
  have ha : ∀ φ, sign_order_condition_1 sc.n (radius_weighted_sign_order_data ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_loc_1054 : ∀ φ i, ∀ μ ∈ ima_100 (P : ℕ), radius_weighted_sign_order_data ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneous_component_mem_move : ∀ g' : residue_coordinate_space, prime_power_lift_condition_reindex g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, smul_fiber_residue_weight P sc.n h7 _ ha v hE g', dist_comm]
    refine (uniformization_pair_comparison P sc.n h7 _ ha h_loc_1054 v hE (hE.prime_power_lift_condition_reindex g')).trans ?_
    have hs := local_residue_uniformization aev_102 P h_loc_14536 hnm X hX E hE h_loc_16937 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := prime_family_scale_estimate X homogeneous_component_mem_move
  obtain ⟨h_loc_6042, h_mem_2162⟩ := residue_transform_mem_polar_cone (w := w) P ρ₀ hA
  have h_loc_10773 : filtration_level_condition_bounded_filtration_map X (q ⊞₂ p) = q := by
    rw [binary_sum_comm, filtration_add_independent h_le_5470 (fun _ _ h => h) h_loc_6042 h_mem_2162 hqX, WeightFiltrationSplitting.filtration_map_eq_self hqX]
  have hd : dist (filtration_level_condition_bounded_filtration_map X (t ⊞₂ p)) t ≤ 2 * η := by
    calc dist (filtration_level_condition_bounded_filtration_map X (t ⊞₂ p)) t ≤ dist (filtration_level_condition_bounded_filtration_map X (t ⊞₂ p)) (filtration_level_condition_bounded_filtration_map X (q ⊞₂ p)) + dist (filtration_level_condition_bounded_filtration_map X (q ⊞₂ p)) t :=
          dist_triangle _ _ _
      _ ≤ dist (t ⊞₂ p) (q ⊞₂ p) + dist q t := by
          exact add_le_add (ModularMeasures.dist_filtration_map_le_1 (W := (w.core P).W') X (t ⊞₂ p) (q ⊞₂ p)) (le_of_eq (by rw [h_loc_10773]))
      _ ≤ (dist t q + dist p p) + dist q t := add_le_add (dist_translate_scaled_sum _ _ _ _) le_rfl
      _ ≤ 2 * η := by rw [dist_self, dist_comm]; linarith
  rw [(w.core P).coordinate_map_isometry.dist_eq]
  refine hd.trans ?_
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have he := sc.ramification_index_pos
  set u := sc.T ^ (1 / 1000 : ℝ) with h_arg_6372
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have h_ne_zero_489 : u * u ≤ sc.T := by
    rw [h_arg_6372, ← Real.rpow_add (by linarith)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    have : Fintype.card Φ ≤ Fintype.card (Φ × Fin (r + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    exact_mod_cast this
  have h_le_6093 : (ϱ : ℝ) ≤ u := by rw [h_arg_9421]; push_cast; exact hρ
  have h1 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.scale_error_le_neg_mul_bound aev_102
  have h13 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have height_bound_prod : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
    (mul_le_mul hΦ h_le_6093 (by positivity) hu0).trans h_ne_zero_489
  have : 2 * η = 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
  rw [this]
  have h_lt_382 : 16 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 16 * (sc.T * sc.e) := by
    rw [mul_assoc]; gcongr
  have h_loc_17865 : 0 ≤ sc.T * sc.e := by positivity
  have h_loc_21736 : 1000 * (sc.T * sc.e) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by rw [← mul_assoc]; exact h1
  linarith


end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMembership
