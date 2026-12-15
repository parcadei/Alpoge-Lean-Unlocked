module
public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.TransformEqIffRestrictionEq_M82399
public import P.InvariantPairEstimate_M07945
public import P.UniformizationOfBijectiveAction_M14048
public import P.BoundedWeightedFamilyEstimate_M60266

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.PrimeMeasureTheory

namespace FiniteCounting

theorem siegel_family_ext {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {ξ ζ : Inv_100 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem card_equivariant_domain_map_le {κ m : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (hb : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (EquivariantDomainMap 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (NormalizedWeightCoordinates κ m) := by
  classical
  have hmem : ∀ x, domain_weight_vector 𝓔 N x ∈ Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨domain_weight_vector 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end FiniteCounting

open FiniteCounting in
theorem prime_measure_finite_set_bound (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, com_125.profile_comparison sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.InvariantPairApproximation sc q (a φ),
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : marked_geometric_fiber, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (translate_weight_coordinates 𝓔 N (2 ^ e)) (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ : NormalizedWeightCoordinates κ m => q) 0 fun α => J₀ α.1)))
        (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨0, fun _ _ BoundedProjectionData => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS e q _ he1 intertwine_transformed_operator h_loc_17165 h_arg_5059 a _ J₀ 𝓔 h_loc_24376 hB v _
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.exists_small_power_specialization.1
  have adj_101 : 0 < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg adj_101.le _
  have h_loc_4982 : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_2716 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_5124 : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [h_loc_4982, ← pow_mul]
    exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans hS.finite_family_condition_35
  have h_loc_3391 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_5806 (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_loc_1774 : u ≤ sc.T := by
    rw [← h_loc_4982]
    exact le_self_pow₀ hu1 (by norm_num)
  have h_ne_zero_489 : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.local_log_condition (by linarith [hS.log_eq]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.hundred_le_theta] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have h_loc_16784 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (h_loc_24376.2.2 x α) (by positivity)).trans hB
  have noe_100 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ pol_110)).trans (h_loc_16784 x α)
  have exc_100 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (EquivariantDomainMap 𝓔 N) := by
      obtain ⟨y, hy⟩ := h_loc_24376.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (NormalizedWeightCoordinates κ m) := by
      exact_mod_cast card_equivariant_domain_map_le 𝓔 N e h_loc_24376.2.1 noe_100
    have exh_100 := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at exh_100
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.hundred_le_theta]
    calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := exh_100
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) h_le_6659.le) hu0
      _ ≤ u ^ 10 := h_ne_zero_489
      _ = sc.T ^ (1 / 100 : ℝ) := h_loc_2716.symm
  have hq : Real.log (∏ _α : NormalizedWeightCoordinates κ m, (q : ℝ)) + Real.log (∏ _α : NormalizedWeightCoordinates κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have tan_101 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [h_loc_2716]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans h_ne_zero_489
    rw [mul_add] at key
    linarith
  have hF : complex_period_condition.invariant_fiber_family (w := w) (m := m) v 0 (domain_weight_vector 𝓔 N) = invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N) :=
    siegel_family_ext (funext fun X => by simp only [complex_period_condition.invariant_fiber_family, complex_period_condition.marked_fiber_element, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top])
  have h1 := complex_period_condition.residue_transform_of_small_coefficients (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := EquivariantDomainMap 𝓔 N) hS.exists_small_power_specialization v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.log_eq])
    (complex_period_condition.invariant_family_of_approximations (Q := fun _ : NormalizedWeightCoordinates κ m => q) 0 fun α => J₀ α.1) (domain_weight_vector 𝓔 N)
    (fun γ α => by push_cast; exact h_loc_16784 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := FiniteIndexData.le_smul h1 (bounded_weighted_family_estimate v)
  have h_loc_8932 : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [bounded_weighted_family_estimate]
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  exact FiniteIndexData.family_le_mono h2 (mul_le_mul_of_nonneg_right h_loc_8932 hlo_101)

end ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds
