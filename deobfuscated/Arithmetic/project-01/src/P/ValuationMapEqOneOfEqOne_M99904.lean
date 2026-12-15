module
public import P.RelativePlaceValuesLowerBound_M04729

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem valuation_map_le_one_iff (h : IsAbovePlace_1 w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have combined_constant_le : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ combined_constant_le,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem valuation_map_eq_one_of_eq_one (h : IsAbovePlace_1 w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have height_cons_one_le_sum : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((valuation_map_le_one_iff h u).2 hu.le) ?_
  have hinv := (valuation_map_le_one_iff h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 height_cons_one_le_sum)).1 hinv

private theorem place_order_algebra_map_1 (h : IsAbovePlace_1 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    placeOrder_1 w'' (algebraMap L' L'' x) =
      placeOrder_1 w' x * placeOrder_1 w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [placeOrder_1]
  have uniformizer_ne_zero_1 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := placeOrder_1 w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, placeOrder_1, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k uniformizer_ne_zero_1) x).symm
  have wed_100 : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, valuation_map_eq_one_of_eq_one h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [placeOrder_1, wed_100, WithZero.log_zpow, smul_eq_mul, placeOrder_1, mul_neg]

private theorem place_order_map_uniformizer_ne_zero (h : IsAbovePlace_1 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    placeOrder_1 w'' (algebraMap L' L'' π) ≠ 0 := by
  have uniformizer_ne_zero_1 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have height_cons_one_le_sum : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using uniformizer_ne_zero_1
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have exh_100 : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [placeOrder_1] using h0
  rw [← WithZero.exp_log height_cons_one_le_sum, exh_100, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem normalized_log_abs_tower {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : IsAbovePlace_1 w' w'') (c : L') :
    normalizedLogAbs_1 w w'' (algebraMap L' L'' c) = normalizedLogAbs_1 w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (placeOrder_1 w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast place_order_map_uniformizer_ne_zero h hπ
  unfold normalizedLogAbs_1
  rw [IsScalarTower.algebraMap_apply L L' L'', place_order_algebra_map_1 h hπ c,
    place_order_algebra_map_1 h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (placeOrder_1 w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section DifferentialExactness

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def exterior_base_change : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def exterior_differential_base_change : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((exterior_base_change (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem map_exterior_differentials_1 (v : Fin g → Ω[K'⁄L']) :
    exterior_differential_base_change L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [exterior_differential_base_change, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem field_extension_map_smul (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    exterior_differential_base_change L' L'' K' K'' (a • x) = algebraMap K' K'' a • exterior_differential_base_change L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem base_change_dlog (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem in_log_lattice_base_change (h_arg_3680 : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : InLogLattice_1 (h_arg_3680.comap (algebraMap K' K'')) c ω) :
    InLogLattice_1 h_arg_3680 (algebraMap K' K'' c) (exterior_differential_base_change L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [field_extension_map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [field_extension_map_smul, map_exterior_differentials_1]
  congr 2
  funext i
  exact base_change_dlog L' L'' K' K'' (u j i)

private theorem base_change_volume_form_trans {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : AffineFunctionFieldModel L K g) :
    exterior_differential_base_change L' L'' K' K'' (m.base_change_volume_form L' K') = m.base_change_volume_form L'' K'' := by
  simp only [AffineFunctionFieldModel.base_change_volume_form, field_extension_map_smul, map_exterior_differentials_1, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end DifferentialExactness

theorem number_field_ideal_estimate_holds : relative_place_values_lower_bound := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' h_arg_3680 hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ h_arg_3680.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, valuation_map_le_one_iff hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, h_loc_3002, rfl⟩
  rw [← normalized_log_abs_tower w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have is_unit_of_matrix_base_change := in_log_lattice_base_change L' L'' K' K'' h_arg_3680 _ _ h_loc_3002
  rwa [base_change_volume_form_trans, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at is_unit_of_matrix_base_change

end w_arith.AbelianHeights_1
