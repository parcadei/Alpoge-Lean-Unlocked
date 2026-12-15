module
public import P.ExistsCyclicGeneratorOfNonCm_M19372
public import P.ExistsLatticeHomothety_M13299
public import P.ExistsCokernelGeneratorOrderDet_M70969
public import P.MemPeriodLatticeIffExistsIntCoeffs_M00696
public import P.LatticeMapGaloisStable_M49523
public import P.ExistsPeriodRepresentatives_M78374
public import P.EqZeroIffMemLattice_M64649
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem exists_point_of_local_factors (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, PrescribedLocalFactors X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          map_affine_points_1 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := sharp_szpiro_conjecture_holds_1
  obtain ⟨h_arg_8125, coeff_add_2, h_analytic_22, hca, h_arg_14216⟩ := exists_lattice_homothety f hΔ a
  obtain ⟨h_le_824, valuation_det_le_of_span, h_loc_16297, hcb, h_arg_13432⟩ := exists_lattice_homothety f hΔ b
  have h_iff_13 := mem_scaled_lattice_iff_5 h_arg_14216
  have h_loc_15134 := mem_scaled_lattice_iff_5 h_arg_13432
  set μ := matrix_factor X₀ (f.τ a) with h_arg_11858
  have hμ0 : μ ≠ 0 := matrix_factor_ne_zero h_le_5730
  obtain ⟨hμ₁, hμ₂⟩ := matrix_factor_identities h_le_5730
  have hlo_102 : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, h_arg_7427⟩ : ∃ β, β = valuation_det_le_of_span / coeff_add_2 * μ := ⟨_, rfl⟩
  have h_ne_zero_1056 : β ≠ 0 := h_arg_7427 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have h_loc_2456 : β ∈ root_relation_subgroup h_arg_8125 h_le_824 := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (h_iff_13 ω).mp hω
    refine (h_loc_15134 _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← hlo_102 m k, h_arg_7427]
    field_simp
  have h_loc_17780 : ∀ γ ∈ root_relation_subgroup h_arg_8125 h_le_824, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | h_ne_zero_669
    · exact ⟨0, by simp⟩
    have hγ' : γ * coeff_add_2 / valuation_det_le_of_span ∈ root_relation_subgroup (period_pair_of_tau (f.τ a)) (period_pair_of_tau (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := mem_period_lattice_iff_exists_int_coeffs.mp hω
      obtain ⟨u, v, huv⟩ := (h_loc_15134 _).mp (hγ _ ((h_iff_13 _).mpr ⟨m, k, rfl⟩))
      refine mem_period_lattice_iff_exists_int_coeffs.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, h_loc_10645⟩ := exists_matrix_with_prescribed_factor hγ' (div_ne_zero (mul_ne_zero h_ne_zero_669 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [matrix_factor_smul, ← h_arg_11858, eq_div_iff hcb] at h_loc_10645
    have hγ : γ = k * μ * valuation_det_le_of_span / coeff_add_2 := by
      rw [h_loc_10645]
      field_simp
    rw [hγ, h_arg_7427]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ coeff_add_2 * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = coeff_add_2 * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ h_le_824.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [h_loc_15134]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc coeff_add_2 * ((u : ℂ) + v * f.τ b) = coeff_add_2 / valuation_det_le_of_span * (valuation_det_le_of_span * (u + v * f.τ b)) := by field_simp
        _ = coeff_add_2 / valuation_det_le_of_span * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [h_arg_7427]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, h_arg_7427]
      field_simp
  let φ := (uniformization_hom hF h_analytic_22).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have h_ne_zero_323 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine is_unit_of_dvd_generator_entries h_le_5730 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have exists_det_difference_representation : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change weierstrass_uniformization_point _ h_arg_8125 (ℓ w) = 0 ↔ _
    rw [eq_zero_iff_mem_lattice hF h_analytic_22, h_iff_13]
    constructor
    · rintro ⟨m, k, uniform_intermediate_valuation_condition_1⟩
      rw [hℓ, div_eq_iff hμ0] at uniform_intermediate_valuation_condition_1
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← hlo_102 m k]
        exact mul_left_cancel₀ hca (uniform_intermediate_valuation_condition_1.trans (by ring))
      obtain ⟨h0, h1⟩ := (int_add_mul_tau_inj (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, hlo_102]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, h_loc_11950, hcyc⟩ := exists_element_add_order (h_ne_zero_323 ▸ h_le_5730.1) hprim φ exists_det_difference_representation
  refine ⟨φ w₀, h_loc_11950.trans h_ne_zero_323, fun τ h _ h_loc_21296 ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact h_loc_21296 y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := h_loc_17780 _ (lattice_map_galois_stable τ hF h hτ₂ h_analytic_22 h_loc_16297 h_loc_2456)
  obtain ⟨m, hm⟩ := h_loc_17780 _ (lattice_map_galois_stable τ.symm hF (hsymm h) (hsymm hτ₂) h_analytic_22 h_loc_16297 h_loc_2456)
  have global_bound_of_local_estimates_1 : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ h_ne_zero_1056 h1
  have projection_intertwines_matrix : ∀ z, τ β * z ∈ h_le_824.lattice ↔ β * z ∈ h_le_824.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one global_bound_of_local_estimates_1 with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair h_le_824 h_ne_zero_1056
  obtain ⟨s, hs⟩ := exists_period_representatives (L := h_arg_8125) (L' := L') fun ω hω ↦ (hL' ω).mpr (h_loc_2456 ω hω)
  obtain ⟨L'', s'', h_loc_9724, hs'', e, he⟩ := period_scaling_of_sharp_szpiro τ hF h hτ₂ h_analytic_22 h_loc_16297 h_ne_zero_1056 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (eq_zero_iff_mem_lattice hF h_analytic_22 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = weierstrass_uniformization_point _ h_arg_8125 t := by
      change weierstrass_uniformization_point _ h_arg_8125 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, weierstrass_map_add hF h_analytic_22,
        (eq_zero_iff_mem_lattice hF h_analytic_22 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((projection_intertwines_matrix _).mp ((h_loc_9724 _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end Corollaries_1.SubspaceDegree
