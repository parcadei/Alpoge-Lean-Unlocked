module

public import P.InvariantPairEstimate_M07945
public import P.PrimeFieldIntCastEqIffDvd_M04424
public import P.RealParameterBound_M99192
public import P.InvariantPairFamilyEstimate_M15877
public import P.PrimeWeightTransfer_M64957
public import P.ScaleErrorLtOne_M23575
public import P.AdjacentNormDifferenceLe_M58997

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData Classical

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def projective_reduction_1 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def extended_residue_parameter {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → marked_geometric_fiber) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • marked_fiber_observable P n (sign_order_of_weights (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem lattice_point_height_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_mem_1543 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (log_height_le_of_size_bound : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_4013 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → marked_geometric_fiber)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, nonnegative_function_family_bound sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (exh_100 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.InvariantPairApproximation sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, wit_102 (Inv_100.smul (c i) (eval2_pderiv_sum_smul_map Q' (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i)))) (R / t) o) :
    Full_1.siegel_scale_estimate sc (sc.τ / sc.T)
      (has_100 hν pt t R fun i => Inv_100.smul (c i) (eval2_pderiv_sum_smul_map Q' (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν i))) (extended_residue_parameter P sc.n ν nd t c ρ₀ g E)
          (projective_reduction_1 (P : ℕ) pt))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨h_le_8493, h_loc_2699, -, -, -, -⟩ := PrimeConfiguration.neg_mul_error_comparison aev_102
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have abv_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_mem_1236 : ∀ i, FiniteIndexData.cartier_image_condition (Inv_100.smul (c i) (eval2_pderiv_sum_smul_map Q' (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    PrimeConfiguration.invariant_pair_family_estimate aev_102 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (exh_100 i) hnm
  have h_loc_10644 := PrimeConfiguration.lattice_point_scale_bound_1 aev_102 hν hk h_mem_1543 exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound t htT h_le_4013 R h_loc_22470 hΛ _ ho h_mem_1236 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have h_loc_20222 := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    invariant_approximation_of_modular_divisibility aev_102 (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (exh_100 i) hnm X hX
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 5) _ h_loc_20222
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω szp_100 h_loc_10644) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
      mul_le_mul_of_nonneg_right h_mem_1543 (Real.rpow_nonneg adj_101.le _)
    linarith
  · rintro P - ⟨h4, hinj, hme_108⟩ E hE h_loc_11213
    have h_le_1393 : ∀ i, dist (w.A.map_105 P ((eval2_pderiv_sum_smul_map Q' (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i))).Y X))
        ((w.core P).exi_102 (marked_fiber_observable P sc.n (sign_order_of_weights (ρ₀ i) (g i)) E (nd i))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE h_loc_11213
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • marked_fiber_observable P sc.n (sign_order_of_weights (ρ₀ i) (g i)) E (nd i) with hy
    have int_109 : ∀ v, extended_residue_parameter P sc.n ν nd t c ρ₀ g E (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν i)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [extended_residue_parameter, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.map_105 P ((Inv_100.smul (c v) (eval2_pderiv_sum_smul_map Q' (nd v) (ρ₀ v) (invariant_family_of_approximations (ρ₀ v) (J v)))).Y X))
        ((w.core P).exi_102 (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      intro v
      have h_le_1258 : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.map_105 P (c v • (eval2_pderiv_sum_smul_map Q' (nd v) (ρ₀ v) (invariant_family_of_approximations (ρ₀ v) (J v))).Y X))
        ((w.core P).exi_102 (c v • marked_fiber_observable P sc.n (sign_order_of_weights (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2, (w.core P).map_nnreal_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul h_le_1258 (h_le_1393 v) dist_nonneg (Real.rpow_nonneg adj_101.le _)
    have hsum : ∑ v, dist (w.A.map_105 P ((Inv_100.smul (c v) (eval2_pderiv_sum_smul_map Q' (nd v) (ρ₀ v) (invariant_family_of_approximations (ρ₀ v) (J v)))).Y X))
        ((w.core P).exi_102 (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have height_ratio_le : 2 * (∑ v, dist (w.A.map_105 P ((Inv_100.smul (c v) (eval2_pderiv_sum_smul_map Q' (nd v) (ρ₀ v) (invariant_family_of_approximations (ρ₀ v) (J v)))).Y X))
        ((w.core P).exi_102 (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
      rw [div_le_iff₀ matrix_comparison_of_local_data]
      linarith
    have h_loc_14708 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) adj_101 htT
    have h_le_6587 : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have hlo_156 : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (hme_108 y _ int_109) ?_
    beta_reduce
    linarith

theorem lattice_point_height_bound_1 {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (h_mem_1543 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (log_height_le_of_size_bound : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_4013 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → marked_geometric_fiber)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, nonnegative_function_family_bound sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (exh_100 : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.InvariantPairApproximation sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (h_le_1058 : o ≤ 1 / 100) (ho : ∀ i, wit_102 (Inv_100.smul (c i) (eval2_pderiv_sum_smul_map (fun _ => q₀) (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, nonnegative_function_family_bound sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.InvariantPairApproximation sc q₀ (a' α)) (δ₀ : ℝ)
    (hlo_133 : sc.ω.hol_101 (1 / 8) fun P => ∀ E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν i))) (extended_residue_parameter P sc.n ν nd t c ρ₀ g E)
          (projective_reduction_1 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • marked_fiber_observable P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    SquareCornerBounds (has_100 hν pt t R fun i => Inv_100.smul (c i) (eval2_pderiv_sum_smul_map (fun _ => q₀) (nd i) (ρ₀ i) (invariant_family_of_approximations (ρ₀ i) (J i))))
      (Inv_100.smul c' (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)) (δ₀ + prime_power_residue_family_condition.neg_mul_error_bound sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, h_le_6345, h_loc_7572, h_le_1057, h_le_4208⟩ := PrimeConfiguration.neg_mul_error_comparison aev_102
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, matrix_comparison_of_local_data⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_nonneg adj_101.le _
  have abv_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, matrix_comparison_of_local_data⟩ α := by
      have h1 := hQ ⟨0, matrix_comparison_of_local_data⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (exh_100 ⟨0, matrix_comparison_of_local_data⟩ α)
  have hS := lattice_point_height_estimate (Q' := fun _ => q₀) aev_102 hν hk h_mem_1543 exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound t htT h_le_4013 R h_loc_22470 hΛ nd hnd c ρ₀ hc hst hg
    hnm exh_100 J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := PrimeConfiguration.prime_weight_transfer aev_102 q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have h_mem_1236 := fun i => PrimeConfiguration.invariant_pair_family_estimate (Q' := fun _ => q₀) aev_102 (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (exh_100 i) hnm
  have projective_scalar_extension := PrimeConfiguration.lattice_point_estimate aev_102 hν hk h_mem_1543 exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound t htT h_le_4013 R h_loc_22470 _ ho h_mem_1236
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tau_pos adj_101
  have h_mem_2368 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_pos.le (by linarith [sc.hundred_le_thirtieth_power])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    linarith
  have hε : prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 10 * o + prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 / 2 := by linarith
  have hN := PrimeConfiguration.prime_power_box_estimate aev_102 hΛ hτ h_mem_2368 hnm hq hlq projective_scalar_extension hTR hε hS hTS hlo_133
  refine (hN X hX).trans ?_
  have h_le_6587 : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition
