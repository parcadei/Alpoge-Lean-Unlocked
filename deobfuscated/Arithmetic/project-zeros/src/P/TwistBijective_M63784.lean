module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CardTranslatedCarriesLe_M19106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.SmallResidueSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem le_congr_values {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = coordinate_values.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act coordinate_values y' δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X h_le_5470

private theorem proj_prod_comm_apply {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : Inv_100 w (Γ × Δ))
    (X : characteristic_locus → Δ) :
    (FiniteIndexData.push (FiniteIndexData.exi_108 (Equiv.prodComm Δ Γ) (FiniteIndexData.uniform_fibers_of_equiv _) y)).Y X = (Inv_100.proj y).Y X := by
  classical
  by_cases h : ∃ U : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : siegel_uniformization_1 (exi_114 U X) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodComm Δ Γ)
    rw [FiniteIndexData.push_family_apply_1 _ X U hU, Inv_100.proj_coordinate_eq y U X hU']
    rfl
  · have h' : ¬ ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hC (Equiv.prodComm Γ Δ)⟩
    show FiniteIndexData.siegel_family_projection _ X = Inv_100.evaluate_invariant_family y X
    unfold FiniteIndexData.siegel_family_projection Inv_100.evaluate_invariant_family
    simp [h, h']

private theorem twist_bijective {κ m N N₁ : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (D : NormalizedWeightCoordinates κ m → ZMod N₁) :
    Function.Bijective fun x : EquivariantDomainMap 𝓔 N => twist_equivariant_map x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [twist_equivariant_map, combine_residue_families_1]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [twist_equivariant_map, combine_residue_families_1]


private theorem prime_power_residue_error_le {sc : RationalUltrascale} {Θ x S τ : ℝ} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √x + 8 * int_to_lex_product τ S ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have pol_110 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) pol_110
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have exc_101 : 0 < t := Real.rpow_pos_of_pos h_loc_18580 _
  have ten_101 : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have h_loc_10696 : sc.T = t ^ 27000 := by
    have h1 := ten_101 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast log_height_nat_cast_le_finrank_mul 27000
  have h_le_3891 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h exc_101.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [h_loc_10696] at pol_110
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr pol_110)
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_le_8218 : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := theta_pow_le_scale_1
        _ = (t ^ 9) ^ 3000 := by rw [h_loc_10696, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [ten_101, ← log_height_nat_cast_le_finrank_mul]
    norm_num
  have hlo_101 : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → prime_power_residue_family_condition.neg_mul_error_bound sc k = (t ^ n)⁻¹ := by
    intro k n analytic_bound_of_normalizer_reduction
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [ten_101, mul_neg, analytic_bound_of_normalizer_reduction, Real.rpow_neg exc_101.le, log_height_nat_cast_le_finrank_mul]
  have h_le_335 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = (t ^ 9000)⁻¹ := hlo_101 1 9000 (by norm_num)
  have h_le_2131 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = (t ^ 1000)⁻¹ := hlo_101 3 1000 (by norm_num)
  have h_loc_25196 : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_3891 9)
  have hx' : x ≤ t ^ 27 := by
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos exc_101 n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ mem_base_of_mem_dvr_localizations h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [h_loc_10696, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨h_loc_22993 ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ mem_base_of_mem_dvr_localizations)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [h_loc_22993]; gcongr
      _ = t ^ 54 := by ring
  have h_loc_20735 : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow h_le_4907 hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← log_height_nat_cast_le_finrank_mul, ← log_height_nat_cast_le_finrank_mul, ← Real.rpow_mul exc_101.le]
          norm_num
  have h_mem_1138 : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have h_le_409 : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_3891 6)
  have h_le_3347 : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : int_to_lex_product τ S ≤ (t ^ 1100)⁻¹ := by
    unfold int_to_lex_product
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [h_le_335]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have h_loc_18083 : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [h_le_2131]
  have h_loc_102 : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)
        (FiniteIndexData.square_corner_bounds_map 1 id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁))) (prime_power_residue_family_condition.neg_mul_error_bound sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 _ valuation_range _ _ Q _ _ h_loc_21966 J N₁ _ hN₁
  classical
  set hat : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) :=
    FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite
      (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)
  let h_loc_16278 : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ZMod N₁) → has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N := fun p D =>
    (fun α => p.1 α + ((domain_weight_vector 𝓔 N p.2 α - domain_weight_vector 𝓔 N (twist_equivariant_map p.2 D) α : ℤ) : ZMod (Q α.2)), twist_equivariant_map p.2 D)
  let act : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ZMod N₁) → has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), twist_equivariant_map p.2 D)
  have finite_family_of_valuation_bound : ∀ (x : EquivariantDomainMap 𝓔 N) (D : NormalizedWeightCoordinates κ m → ZMod N₁),
      twist_equivariant_map (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [twist_equivariant_map, combine_residue_families_1]
  have hus : ∀ (x : EquivariantDomainMap 𝓔 N) (D : NormalizedWeightCoordinates κ m → ZMod N₁),
      ((twist_equivariant_map x D).1, fun α => (twist_equivariant_map x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [twist_equivariant_map, combine_residue_families_1]
  have h_bij_7 : ∀ D, Function.Bijective fun p => h_loc_16278 p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((domain_weight_vector 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        domain_weight_vector 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [h_loc_16278, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (finite_family_of_valuation_bound q.2 D)
      simp only [h_loc_16278, finite_family_of_valuation_bound q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (finite_family_of_valuation_bound q.2 D)
      simp only [act]
      ring
  have hA : Le h_loc_16278 hat (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁)) 0 := by
    refine ⟨h_bij_7, fun A X _ => ?_⟩
    have hg : ∀ p D, scale_valuation_representation 1 (h_loc_16278 p D).1 (h_loc_16278 p D).2 = scale_valuation_representation (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [scale_valuation_representation, h_loc_16278]
      push_cast
      ring
    have e : hat.Y (fun o => h_loc_16278 (A o) (X o)) = hat.Y A := by
      show (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (h_loc_16278 (A o) (X o)).1 (h_loc_16278 (A o) (X o)).2) =
        (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N, ∀ D : NormalizedWeightCoordinates κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = h_loc_16278 p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have wed_100 : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, h_loc_16278, twist_equivariant_map, combine_residue_families_1, domain_weight_vector, wed_100]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) with h_loc_17124
  have lie_103 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h_loc_18580 : (0 : ℝ) < sc.T := by have := sc.hundred_le_thirtieth_power; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have le_theta_1 : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.kappa_le_theta
    have h_loc_16964 : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.index_le_radius
    have hr := hS.r_le
    have hΘ := hS.hundred_le_theta
    have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have h_le_4907 : 0 ≤ τ := by positivity
  have h_le_367 : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have h_ne_zero_1243 : (0 : ℝ) < sc.T ^ 10 := pow_pos h_loc_18580 10
    rw [hτ, div_le_iff₀ lie_103]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ h_ne_zero_1243]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have h_le_2334 : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
    calc S ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (h_loc_21966 α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨h_loc_6446, hτ1, h_loc_12195⟩ := prime_power_residue_error_le hE.exists_small_power_specialization hS.hundred_le_theta (by simpa using hS.theta_pow_le_scale) hx0 le_theta_1 h_le_4907 h_le_367 hS0 h_le_2334
  have hM : FiniteIndexData.dist_le_of_observable_family_close hat S 8 (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √x) := by
    have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin, hx] using h_loc_6446
    have h := prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds hE.exists_small_power_specialization hσ (fun α => le_trans (h_loc_21966 α.2) (by
      have := Real.rpow_nonneg h_loc_18580.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = x := by simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact FiniteIndexData.analytic_matrix_bounds_map_1 padic_coefficient_condition_of_finite h
  have h_loc_18314 : ((Finset.univ.filter fun p : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
      act p.1 p.2 ≠ h_loc_16278 p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) * Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁)) := by
    refine le_trans ?_ (ExtendedRiemannHypothesis_1.CyclicMeasure.card_any_carry_le 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := FiniteIndexData.filtered_pair_density_bound hA hbij h_le_4907 hτ1 (by convert h_loc_18314) hM
  have hC : Le act (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N)))
      (FiniteIndexData.square_corner_bounds_map 1 id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁))) 0 :=
    FiniteIndexData.injective_action_transport hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := FiniteIndexData.lintegral_le_of_exceptional_set hB hC
  have hE : Le act (FiniteIndexData.square_corner_bounds_map 1 Prod.fst hat) (FiniteIndexData.square_corner_bounds_map 1 id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁)))
      (0 + prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √x + 8 * int_to_lex_product τ S + 0) := by
    refine le_congr_values (fun X => ?_) (fun X => ?_) hD
    · simp only [FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.square_corner_bounds_map, FiniteIndexData.exists_bounded_local_ideal_expansion, MetricCone.zero_box_add_1]
    · simp only [FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.square_corner_bounds_map, FiniteIndexData.exists_bounded_local_ideal_expansion, MetricCone.zero_box_add_1]
  have hF := FiniteIndexData.family_le_reindex hE (Equiv.prodComm (EquivariantDomainMap 𝓔 N) (has_bounded_valuation_representation (κ := κ) Q))
  have hG := FiniteIndexData.invariant_product_action (h_loc_16278 := fun x D => twist_equivariant_map x D) (fun D => twist_bijective D) (fun p d => rfl) hF
  refine FiniteIndexData.family_le_mono (le_congr_values (fun X => proj_prod_comm_apply _ X) (fun _ => rfl) hG) ?_
  linarith
