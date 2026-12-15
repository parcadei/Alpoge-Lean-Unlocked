module
public import P.DedekindExtensionCondition_M65650

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module

section ideal_growth_bound

variable {L : Type} [Field L] [NumberField L]

private theorem place_order_mul_1 (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder_1 w (x * y) = placeOrder_1 w x + placeOrder_1 w y := by
  unfold placeOrder_1
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem place_order_zpow_1 (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    placeOrder_1 w (x ^ n) = n * placeOrder_1 w x := by
  unfold placeOrder_1
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem place_order_inv_1 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    placeOrder_1 w x⁻¹ = -placeOrder_1 w x := by
  unfold placeOrder_1
  rw [map_inv₀, WithZero.log_inv]

private theorem place_order_pos_iff_valuation_lt_one (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder_1 w x ↔ w.valuation L x < 1 := by
  unfold placeOrder_1
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem abs_norm_cast_ne_zero (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem place_order_abs_norm_pos (w : HeightOneSpectrum (𝓞 L)) :
    0 < placeOrder_1 w (Ideal.absNorm w.asIdeal : L) := by
  rw [place_order_pos_iff_valuation_lt_one w (abs_norm_cast_ne_zero w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem place_order_map_pos_iff (h : IsAbovePlace_1 w w') {x : L} (hx : x ≠ 0) :
    0 < placeOrder_1 w' (algebraMap L L' x) ↔ 0 < placeOrder_1 w x := by
  rw [place_order_pos_iff_valuation_lt_one _ ((map_ne_zero _).2 hx), place_order_pos_iff_valuation_lt_one _ hx, h]

private theorem place_order_map_eq_zero (h : IsAbovePlace_1 w w') {x : L} (hx : x ≠ 0)
    (h0 : placeOrder_1 w x = 0) : placeOrder_1 w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (placeOrder_1 w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < placeOrder_1 w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, place_order_inv_1]
      omega
    rw [place_order_map_pos_iff h (inv_ne_zero hx), place_order_inv_1] at hinv
    omega
  · exact heq
  · rw [place_order_map_pos_iff h hx] at hgt
    omega

private theorem place_order_map_cross_mul (h : IsAbovePlace_1 w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    placeOrder_1 w' (algebraMap L L' x) * placeOrder_1 w N =
      placeOrder_1 w x * placeOrder_1 w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ placeOrder_1 w N * N ^ (-placeOrder_1 w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : placeOrder_1 w (x ^ placeOrder_1 w N * N ^ (-placeOrder_1 w x)) = 0 := by
    rw [place_order_mul_1 w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), place_order_zpow_1, place_order_zpow_1]
    ring
  have h1 := place_order_map_eq_zero (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, place_order_mul_1 w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    place_order_zpow_1, place_order_zpow_1] at h1
  linear_combination h1

private theorem normalized_log_abs_mul {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbs_1 w w' (x * y) = normalizedLogAbs_1 w w' x + normalizedLogAbs_1 w w' y := by
  unfold normalizedLogAbs_1
  rw [place_order_mul_1 w' hx hy]
  push_cast
  ring

private theorem normalized_log_abs_tower (h : IsAbovePlace_1 w w') {c : L} (hc : c ≠ 0) :
    normalizedLogAbs_1 w w' (algebraMap L L' c) =
      -((placeOrder_1 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := abs_norm_cast_ne_zero w
  have h_lt_1150 : 0 < placeOrder_1 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (place_order_map_pos_iff h hN).2 (place_order_abs_norm_pos w)
  have key : (placeOrder_1 w' (algebraMap L L' c) : ℝ) * placeOrder_1 w (Ideal.absNorm w.asIdeal : L) =
      placeOrder_1 w c * placeOrder_1 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast place_order_map_cross_mul h hc hN
  have eva_108 : (placeOrder_1 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast h_lt_1150.ne'
  unfold normalizedLogAbs_1
  rw [key, mul_div_assoc, div_self eva_108, mul_one, neg_mul]

end ideal_growth_bound

private theorem in_log_lattice_smul_iff {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    InLogLattice_1 O x (b • ω) ↔ InLogLattice_1 O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem place_order_base_change (hF : base_change_volume_form_smul) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).relative_place_values w w' O =
      (fun t => t + normalizedLogAbs_1 w w' (algebraMap L L' c)) '' m.relative_place_values w w' O := by
  have complex_function_pairing := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have analytic_polynomial_condition_of_special_linear : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [AffineFunctionFieldModel.relative_place_values, Set.mem_ofPred_eq, Set.mem_image]
  rw [complex_function_pairing, hb]
  constructor
  · rintro ⟨c', hc', h_loc_3002, rfl⟩
    have combined_constant_le : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨normalizedLogAbs_1 w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, combined_constant_le, ?_, rfl⟩, ?_⟩
    · rw [in_log_lattice_smul_iff O analytic_polynomial_condition_of_special_linear] at h_loc_3002
      rwa [map_mul, map_inv₀]
    · rw [← normalized_log_abs_mul combined_constant_le ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', combined_constant_le, h_loc_3002, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero combined_constant_le ha, ?_, (normalized_log_abs_mul combined_constant_le ha).symm⟩
    rw [in_log_lattice_smul_iff O analytic_polynomial_condition_of_special_linear, map_mul, mul_inv_cancel_right₀ analytic_polynomial_condition_of_special_linear]
    exact h_loc_3002

private def ereal_add_order_iso (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem ereal_add_order_iso_apply (r : ℝ) (x : EReal) : ereal_add_order_iso r x = x + r := rfl

theorem dedekind_number_field_bound_1 : number_field_ideal_condition_13 := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← ereal_add_order_iso_apply]
  unfold AffineFunctionFieldModel.local_height_contribution
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [place_order_base_change hF m hc w w' O, normalized_log_abs_tower hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end w_arith.AbelianHeights_1
