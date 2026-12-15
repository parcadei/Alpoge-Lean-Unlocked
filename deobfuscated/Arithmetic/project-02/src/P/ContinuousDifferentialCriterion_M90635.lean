import P.DirectionalValuationData_M17190

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

theorem continuous_differential_criterion : differentiable_coordinate_condition := by
  intro hL h_arg_12820 h_arg_3259 h_loc_3106 n X _ U V φ B s t hU hφ hB hs h_arg_7052
  obtain ⟨⟨J, hUV⟩, h, hh, log_height_linear_family⟩ := h_arg_7052
  obtain ⟨hV, h_loc_16392, h_loc_11000, -⟩ := hL.change (n + 1) X U V J hU hUV
  have h_loc_13645 : V.IsMeromorphicUnitAtCusp V.α := Submodule.subset_span (hL.germ_control_of_bounded_norm (n + 1) X V hV.1).2.2.2.2.2.2.1
  have h_loc_8752 : V.IsMeromorphicUnitAtCusp φ := h_loc_11000 φ hφ
  have h_loc_92 : V.IsMeromorphicUnitAtCusp B := Submodule.subset_span (h_loc_16392 B hB)
  have hψ : V.IsMeromorphicUnitAtCusp (V.α + (s * t) • B) :=
    Submodule.add_mem _ h_loc_13645 (Submodule.smul_mem _ _ h_loc_92)
  have hβ : V.IsMeromorphicUnitAtCusp (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ h_loc_8752) h_loc_13645
  have h_loc_11811 : V.EffectiveForm_1 (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, log_height_linear_family⟩
  have hmono := (h_arg_12820 n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ h_loc_11811 1 zero_le_one
  have h_loc_2874 := (h_loc_3106 n X V hV).2.2 B (h_loc_16392 B hB) (s * t)
  have hTU : U.IsMeromorphicUnitAtCusp (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (h_arg_12820 n X V (φ + t • B) hV (h_loc_11000 _ hTU)).2.1 s hs
  have hch := (h_arg_3259 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.finrank_adjoin_le_card_of_galois_labels : ℝ) + (s * t) * ((n + 1) * V.flag_functional B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.compact_chart_density_gluing (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
