module
public import P.ExistsRightInverseMinorBound_M48473
public import P.ModNeSelfIff_M15356
public import P.ObservableRelationTrans_M82728

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem abs_root_step_le {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : characteristic_locus) :
    |(((L.q₀ : ℤ) * L.small (L.witt_root_polynomial_bounds c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.MonotoneOrbitBounds k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, h_mem_824⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.MonotoneOrbitBounds k ∧
      0 ≤ L.small (L.witt_root_polynomial_bounds c) (k + 1) ω ∧ L.small (L.witt_root_polynomial_bounds c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.MonotoneOrbitBounds (k + 1), ?_, L.small_coordinates_bounds _ h ω⟩
      simp only [MonotoneOrbitBounds, u]
      obtain ⟨t, mem_base_of_mem_dvr_localizations, height_pair_one⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [mem_base_of_mem_dvr_localizations, height_pair_one]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.one_le_b; nlinarith)
    · have analytic_bound_of_normalizer_reduction : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [MonotoneOrbitBounds, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.residue_eq_2; have := L.one_le_b; nlinarith)
      · rw [analytic_bound_of_normalizer_reduction, L.small_at_top]
        exact_mod_cast L.root_mem_radix_range hc     ω
  obtain ⟨hy0, h_mem_1751⟩ := h_mem_824
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.MonotoneOrbitBounds k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.witt_root_polynomial_bounds c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.witt_root_polynomial_bounds c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.witt_root_polynomial_bounds c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast h_mem_1751.le
    _ ≤ _ := hB'

theorem basis_coordinates_uniformization : ∀ d k, L.n - k = d → k ≤ L.n → siegel_uniformization_1 (derivation_residue_set (L.M k) (L.exi_138 k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv L.configuration_uniformization (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.terminal_residue_eq]
    apply ZMod.val_injective
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have analytic_bound_of_normalizer_reduction : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.directional_succ_mul analytic_bound_of_normalizer_reduction
    have h_loc_20222 := Indep.finite_polynomial_system_estimate hY (L.successor_residue_coordinates analytic_bound_of_normalizer_reduction).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : siegel_uniformization_1 (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := siegel_uniformization_1.comp (L.uniformization_of_lt analytic_bound_of_normalizer_reduction) (f := ⇑(ZMod.castHom (L.step_dvd_orbit_bound k) (ZMod L.s)).toAddMonoidHom)
        (prime_condition_of_surjective _ (ZMod.ringHom_surjective (ZMod.castHom (L.step_dvd_orbit_bound k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have h_le_7119 := h_loc_20222.2.symm.mono
      (FiniteMeasureModels.observable_relation_comp_1 (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (FiniteMeasureModels.random_variable_relation_refl _)
    have hP := uniform_pair_iff.2 ⟨hA, h_loc_20222.1, h_le_7119⟩
    have hR := FiniteMeasureModels.siegel_uniformization_comp_equiv (FiniteMeasureModels.siegel_uniformization_comp_equiv hP (residue_product_equiv_2 L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, mixed_radix_apply]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.exi_138 (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.minor_coordinates_mem_interval (by omega) ω).1).symm⟩
    have e1 : ((L.exi_138 k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.successive_minor_residue_bound analytic_bound_of_normalizer_reduction ω, hB]
      simp [exists_uniform_adjoint_residual_bound, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have h_loc_2056 : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, derivation_residue_set, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, h_loc_2056]
    erw [RingEquiv.apply_symm_apply]
    simp only [derivation_residue_set]
    rw [e1, map_intCast, Int.cast_natCast, zmod_add_mul_reduce]

theorem uniform_basis_coordinates {k : ℕ} (hk : k ≤ L.n) : siegel_uniformization_1 (derivation_residue_set (L.M k) (L.exi_138 k)) := by
  exact L.basis_coordinates_uniformization _ k rfl hk

theorem reconstruct_basis_coordinates_mod {k : ℕ} (hk : k ≤ L.n) : exists_uniform_adjoint_residual_bound (derivation_residue_set (L.M k) (L.exi_138 k)) = L.exi_138 k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.minor_coordinates_mem_interval hk ω
  simp only [exists_uniform_adjoint_residual_bound, derivation_residue_set]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem observable_tail_relation {k : ℕ} (hk : k ≤ L.n) :
    observable_relation (L.exi_138 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.tail_coordinates_joint_minor_bound hk

theorem minor_average_bound {k : ℕ} (hk : k < L.n) :
    thi_100 (fun ω => L.exi_138 k ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) * L.exi_138 (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.uniform_basis_coordinates (k := k + 1) (by omega)
  have hV : Indep (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.successor_residue_coordinates hk).symm.mono (FiniteMeasureModels.random_variable_relation_refl _)
      (FiniteMeasureModels.observable_relation_comp_1 (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have first_period_eq : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have noe_100 : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.orbit_bound_eq_mul k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.residue_eq_2) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := measure_lift_add_error_le hY hV noe_100
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self first_period_eq.ne']] at h
  refine (FiniteMeasureModels.frame_matrix_congr fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.exi_138 (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.minor_coordinates_mem_interval (by omega) ω).1).symm⟩
  have h_lt_39 : B < L.M (k + 1) := by have := (L.minor_coordinates_mem_interval (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.exi_138 k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.successive_minor_residue_bound hk ω, hB]
    have : exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [exists_uniform_adjoint_residual_bound]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, derivation_residue_set, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have spe_100 : exists_uniform_adjoint_residual_bound (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) ω = B := by
    rw [L.reconstruct_basis_coordinates_mod (by omega)]; exact hB
  have hl : L.exi_138 k ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) * L.exi_138 (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : exists_uniform_adjoint_residual_bound (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [exists_uniform_adjoint_residual_bound]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_ne_self_iff _ _ (by rw [L.directional_succ_mul hk]; exact Nat.mul_pos hs0 hM1)
  have hr : exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      exists_uniform_adjoint_residual_bound (derivation_residue_set (L.M (k + 1)) (L.exi_138 (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, spe_100]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact mod_ne_self_iff _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.directional_succ_mul hk]
  exact mul_le_add_mul_iff _ _ _ _ hs0

theorem small_basis_coordinates_mod {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    siegel_uniformization_1 (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds c) k)) := by
  have h := (Indep.finite_polynomial_system_estimate (L.uniformization_of_lt hk) (L.indep_next_small c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.MonotoneOrbitBounds k))).1
  convert h using 1
  funext ω
  simp only [derivation_residue_set, Equiv.coe_addRight]
  rw [L.top_residue_val _ hk ω]
  simp [exists_uniform_adjoint_residual_bound, ZMod.natCast_zmod_val]

theorem small_set_preimage {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    exists_uniform_adjoint_residual_bound (derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (L.witt_root_polynomial_bounds c) k)) = L.small (L.witt_root_polynomial_bounds c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.small_coordinates_bounds (L.witt_root_polynomial_bounds c) hk ω
  simp only [exists_uniform_adjoint_residual_bound, derivation_residue_set]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem small_observable_relation (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    observable_relation (L.small (L.witt_root_polynomial_bounds c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.tail_coordinates_joint_root_bound c hk

theorem adjoint_residual_sum_le_inv {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    thi_100 (fun ω => L.small (L.witt_root_polynomial_bounds c) k ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + (L.q₀ : ℤ) * L.small (L.witt_root_polynomial_bounds c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.indep_next_small c hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
    (FiniteMeasureModels.observable_relation_comp_1 (L.small (L.witt_root_polynomial_bounds c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := measure_lift_add_error_le (L.uniformization_of_lt hk) hind (L.abs_root_step_le hc hk)
  have hN : ((L.MonotoneOrbitBounds k : ℝ) / L.u) / (L.MonotoneOrbitBounds k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.MonotoneOrbitBounds k : ℕ) := by simp only [MonotoneOrbitBounds]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.witt_root_polynomial_bounds c) k ω =
      exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.witt_root_polynomial_bounds c) (k + 1) ω) ω := by
    intro ω
    rw [L.top_residue_val _ hk ω]
    simp [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end PrimeBoundParameters
end com_125
