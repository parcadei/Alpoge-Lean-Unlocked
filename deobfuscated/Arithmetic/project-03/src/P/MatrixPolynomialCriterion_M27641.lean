module
public import P.PolynomialConditionOfDivisorSpaces_M11396

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

private theorem derivation_two_zpow_mul {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem coordinate_ratio_unit_normalization {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : ProjectiveChartData R K g} [CommRing B] [Algebra B K] (a : F.index_type) :
    F.scale ((coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a : witt_transform_of_linear_independent B F.coord) : K) =
      2 ^ (0 : ℤ) * ((coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a : witt_transform_of_linear_independent B F.coord) : K) := by
  simp [coordinate_ratio_unit, F.local_condition_eq]

private theorem specialization_of_polynomial_system {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : ProjectiveChartData R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : divisor_space_polynomial_system_condition) {π : CompatibleCoordinateModel F B}
    {𝒟 : approximate_root_translation_type F B T} (hs : π.LargeParameterHypotheses 𝒟) (i : Fin g) {d : ℤ} {v : witt_transform_of_linear_independent B F.coord}
    (wed_100 : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.coordinate_derivations_1 i v : K) = 2 ^ (d + relative_module_height F i) * (𝒟.coordinate_derivations_1 i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.weighted_norm_mul_le i)) * F.scale (𝒟.coordinate_derivations_1 i v : K) =
      2 ^ (((F.zero_value + (g - 1) * F.unit_value_1 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.weighted_norm_mul_le i) * 𝒟.coordinate_derivations_1 i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, wed_100, derivation_two_zpow_mul, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.weighted_norm_mul_le i = 1 := by simp [CompatibleCoordinateModel.weighted_norm_mul_le, coordinate_factor_2, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [relative_module_height, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.weighted_norm_mul_le i = π.polynomial_eq_1.minor π.base := by simp [CompatibleCoordinateModel.weighted_norm_mul_le, coordinate_factor_2, h0]
    have eva_108 : algebraMap B K (π.weighted_norm_mul_le i) ≠ 0 := hw ▸ (π.polynomial_compatibility_7.map _).ne_zero
    have hw' : algebraMap B K (π.weighted_norm_mul_le i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.scaled_minor_formula, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at eva_108
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.zero_value + g * F.unit_value_1) two_ne_zero) eva_108) ?_
    have e : ((F.zero_value + (g - 1) * F.unit_value_1 :          ℕ) : ℤ) + d =
        ((F.zero_value + g * F.unit_value_1 : ℕ) : ℤ) + (d        + relative_module_height F i) := by
      simp only [relative_module_height, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem matrix_polynomial_criterion_3 : polynomial_evaluation_condition_50 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] witt_transform_of_linear_independent B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : witt_transform_of_linear_independent B F.coord) (wed_100 : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 wed_100), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_loc_2985 : ((algebraMap T (T ⊗[B] witt_transform_of_linear_independent B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (witt_transform_of_linear_independent B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (witt_transform_of_linear_independent B F.coord) (algebraMap R B (c d)) : witt_transform_of_linear_independent B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := witt_transform_of_linear_independent B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (witt_transform_of_linear_independent B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun h_loc_2985 b
  have eval_weighted_homogeneous_smul_1 (d : ℤ) (r : T) (v : witt_transform_of_linear_independent B F.coord) (wed_100 : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v wed_100, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] witt_transform_of_linear_independent B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.index_type) : Units.map ψ.toMonoidHom (tensor_coordinate_unit F B T a) = tensor_coordinate_unit F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin a : witt_transform_of_linear_independent B F.coord)) = 1 ⊗ₜ[B] _
      rw [eval_weighted_homogeneous_smul_1 0 1 _ (coordinate_ratio_unit_normalization a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using eval_weighted_homogeneous_smul_1 0 r 1 (by simp)
  have h_loc_7392 (i : Fin g) (s : T) (v : witt_transform_of_linear_independent B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.coordinate_derivations_1 i v := by
    have e (w : witt_transform_of_linear_independent B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.action_red, ← e]
  refine ⟨{ map_additive_coeffs := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-relative_module_height F i) : Tˣ) : T)
            on_fun_algebra_map := halg
            maps_to_parameter_fiber := fun c z hz => ?_
            map_pole := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            field_on_fun := fun i z => ?_ }, rfl, eval_weighted_homogeneous_smul_1, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have wed_100 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.degree_closure_eq_top ▸ trivial
      induction wed_100 using AddSubgroup.closure_induction with
      | mem v wed_100 =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 wed_100
        have hd' := (hΓ.2 d v).1 hd
        rw [eval_weighted_homogeneous_smul_1 d r v hd', h_loc_7392, h_loc_7392, eval_weighted_homogeneous_smul_1 _ r _ (specialization_of_polynomial_system hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ wed_100 hw => simp only [tmul_add, map_add, smul_add, wed_100, hw]
      | neg v _ wed_100 => simp only [tmul_neg, map_neg, smul_neg, wed_100]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
