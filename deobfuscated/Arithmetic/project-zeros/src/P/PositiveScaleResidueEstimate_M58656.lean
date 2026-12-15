module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.BoundedThetaMeasureWitness_M80052
public import P.PairingResidueWeights_M05742
public import P.FlatUltrafilterModel_M04735
public import P.LocalComponentLifting_M51577
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.FinsetSumMemCone_M24116
public import P.ConeOfNonnegativeFamily_M90789
public import P.MatrixFactorZero_M50049
public import P.FourDimensionalMomentBound_M19532
public import P.SumLocalContributionsEq_M30308
public import P.UniformizationIntSmul_M44717
public import P.UniformizationCoord_M89846
public import P.SignOrderSmulOfBounds_M65160

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

open Classical in
theorem positive_scale_residue_estimate (S : DerivationEmbeddingInvariance D) (hW : com_125.pri_102) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, com_125.nonnegative_function_family_bound n (b β)) (hc : ∀ β, com_125.nonnegative_function_family_bound n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K AnalyticMatrixFamilies : 𝔅 → SignOrderData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_le_1210 : ∀ β i j μ, AnalyticMatrixFamilies β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_loc_14326 : ν (OnePoint.some 1) = 1) (h_le_6071 : ν (OnePoint.some 2) = 2)
    (h_le_1983 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) ^ 2 ≤ matrix_family_bilinear_form (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) := by
  classical
  have polynomial_height_condition_holds_8 : K = fun β => sign_order_of_bounds r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have h_loc_4051 : AnalyticMatrixFamilies = fun β => sign_order_of_profiles r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => h_le_1210 β i j μ
  subst polynomial_height_condition_holds_8 h_loc_4051
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have h_le_363 : ∀ β', sign_order_condition_1 n (a • sign_order_of_bounds r (b β') (c β')) := fun β' =>
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_smul_of_bounds a (hb β') (hc β')
  have hσ : sign_order_condition_1 n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) :=
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_of_binary_support ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have h_loc_2414 : prime_sign_condition p ((3 * a) • sign_order_of_profiles r a (b β) (c β)) :=
    PrimeResidueWeight.sign_order_of_support_bounds r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have h_loc_2692 : siegel_uniformization_1 fun ω => Z ω β := PrimeResidueWeight.uniformization_coord int_109 β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : marked_geometric_fiber, w.exists_multiple_of_eigenvalue_mem p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, h_arg_12439⟩ : ∃ ℓ : OnePoint (ZMod p) → marked_geometric_fiber, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, h_arg_2900⟩ : ∃ y : OnePoint (ZMod p) → SignOrderData r,
      y = fun v => if v ∈ N then a • sign_order_of_bounds r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, h_arg_9824⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) (fun β' => theta_signed_value S n (a • sign_order_of_bounds r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else prime_power_fiber_scaling_finset_sum Finset.univ (fun β' => theta_signed_value S n (a • sign_order_of_bounds r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v := by
    intro v
    rw [h_arg_12439]
    dsimp only
    split_ifs with wed_100
    · rw [hN] at wed_100
      simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
      rcases wed_100 with rfl | rfl | rfl
      · rw [h_loc_14326]; simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
      · rw [h_le_6071]; simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
      · rw [h_le_1983]; simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    · exact hlift v
  have hy : ∀ v, sign_order_condition_1 n (y v) := by
    intro v
    rw [h_arg_2900]
    dsimp only
    split_ifs
    · exact h_le_363 β
    · exact PrimeResidueWeight.sign_order_zero_2 n r
  have definable_irreducible_chart_criterion : ∀ v, denominator_growth_condition p (y v) := by
    intro v
    rw [h_arg_2900]
    dsimp only
    split_ifs
    · exact PrimeResidueWeight.denominator_growth_smul_sign_order r a (b β) (c β)
    · exact PrimeResidueWeight.denominator_zero r
  have weight_difference_bound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', ((3 * a) • sign_order_of_profiles r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [h_arg_2900]
    dsimp only
    split_ifs
    · exact PrimeResidueWeight.sign_order_cast_succ_le r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, admissible_parameter (u v) := by
    intro v
    rw [h_arg_9824]
    dsimp only
    split_ifs
    · exact PrimeResidueWeight.shifted_parameter_admissible S int_109 _ h_le_363 _ _
    · exact PrimeResidueWeight.shifted_parameter_admissible S int_109 _ h_le_363 _ _
  have key := ExtendedRiemannHypothesis_1.PrimeMeasureTheory.sign_order_family_bound_1 S hW hn h_loc_2692 hσ h_loc_2414 N y (fun _ => (0 : SignOrderData r)) hy
    (fun _ => PrimeResidueWeight.sign_order_zero_2 n r) (fun _ => PrimeResidueWeight.denominator_zero r) weight_difference_bound ℓ lift hℓ hlift
    (fun v _ => definable_irreducible_chart_criterion v) u hu (some s)
  have h_loc_24996 : (fun v => optional_residue_weight S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      optional_residue_weight S n ((fun _ => (0 : SignOrderData r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β' => theta_signed_value S n (a • sign_order_of_bounds r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [h_arg_2900, h_arg_12439, h_arg_9824]
    dsimp only
    rw [PrimeResidueWeight.optional_residue_weight_zero_1 S _ h_loc_2692, box_zero_eq_top]
    split_ifs with wed_100
    · exact (PrimeResidueWeight.sum_sign_order_weights S int_109 _ h_le_363 β (ν v)).symm
    · rw [PrimeResidueWeight.optional_residue_weight_zero_1 S _ h_loc_2692, zero_box_add_1]
  have eva_108 : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := eva_108 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := eva_108 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := eva_108 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (sign_order_distance p n (y v) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) +
      sign_order_pairing p n (0 : SignOrderData r) ((3 * a) • sign_order_of_profiles r a (b β) (c β))) =
      3 * sign_order_distance p n (a • sign_order_of_bounds r (b β) (c β)) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, sign_order_distance p n (y v) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) +
        sign_order_pairing p n (0 : SignOrderData r) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) =
        sign_order_distance p n (a • sign_order_of_bounds r (b β) (c β)) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) := by
      intro v wed_100
      rw [h_arg_2900]
      dsimp only
      rw [if_pos wed_100, PrimeResidueWeight.sign_order_pairing_zero, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : isi_100 (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (sign_order_distance p n (y v) ((3 * a) • sign_order_of_profiles r a (b β) (c β)) +
        sign_order_pairing p n (0 : SignOrderData r) ((3 * a) • sign_order_of_profiles r a (b β) (c β))) -
        sign_order_measure p n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) := by
    rw [hsum, PrimeResidueWeight.localized_support_estimate ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← ExtendedRiemannHypothesis_1.PrimeMeasureTheory.pairing_residue_weights S hσ hσ h_loc_2692 (some s)]
    show _ = matrix_family_bilinear_form (theta_signed_value S n _ (fun ω => Z ω β) s) (theta_signed_value S n _ (fun ω => Z ω β) s)
    unfold matrix_family_bilinear_form
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [h_loc_24996]; rfl

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic

