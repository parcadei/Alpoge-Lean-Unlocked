import P.DirectionalValuationData_M17190

noncomputable section

open Filter

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma separated_basis_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {B : X → ℝ}
    (hB : U.SeparatedBasisData B) (m : ℕ) : U.SeparatedBasisData ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, log_height_add_le_of_finrank_le, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using log_height_add_le_of_finrank_le _ _ ih hB

private lemma regular_add_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition)
    {φ χ : X → ℝ} (hφ : U.regular_real_function φ) (hχ : U.regular_real_function χ) (m : ℕ) : U.regular_real_function (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have log_height_add_le_of_finrank_le := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', log_height_add_le_of_finrank_le _ _ hB (separated_basis_nat_smul hM hU hC m),
    log_height_add_le_of_finrank_le _ _ hB' (separated_basis_nat_smul hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma meromorphic_unit_at_cusp_of_regular {U : BoundaryClosedFlags X n} {φ : X → ℝ} (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma regular_function_restrict (hC : mv_polynomial_absolute_value_condition_2) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hV : U.has_unit_multiplier V J) {φ : X → ℝ} (h : U.regular_real_function φ) : V.regular_real_function φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, hme_109, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', hme_109 B hB, hme_109 B' hB', rfl⟩

private lemma flag_functional_nonneg (hH : finrank_span_pow_bound_by_trdeg) {W : BoundaryClosedFlags X (n + 1)} (hW : W.radial_contraction_condition) {φ ψ : X → ℝ}
    (hφ : W.IsMeromorphicUnitAtCusp φ) (hψ : W.IsMeromorphicUnitAtCusp ψ)
    (h_exists_106 : ∃ᶠ l in exists_finite_coordinates_of_rel_prime n, (W.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective ψ ≤ 2 * (W.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective φ) :
    0 ≤ W.flag_functional (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨h_loc_23921, -⟩ := hH n X W hW
  have hφ' := h_loc_23921 φ hφ
  have hψ' := h_loc_23921 ψ hψ
  obtain ⟨l, hl, hlφ, h_arg_2491⟩ := (h_exists_106.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.IsMeromorphicUnitAtCusp ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, h_arg_2491] at hl
  linarith

theorem submodule_differential_bound : directional_valuation_data_of_duality := by
  intro h_loc_2020 h_loc_20706 h_loc_6143 h_arg_10950 h_arg_286 h_arg_6877 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, h_arg_9361⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • exists_bounded_degree_map y + U.α := ⟨_, rfl⟩
  obtain ⟨h_loc_11794, -, -, h_arg_11538, hcover, -⟩ := h_arg_6877 (n + 1) d X U y hU.1 hy
  have h_loc_6282 : U.SeparatedBasisData U.α := (h_loc_2020.germ_control_of_bounded_norm (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_le_7039 : U.IsMeromorphicUnitAtCusp L := meromorphic_unit_at_cusp_of_regular hL
  have hΛ : U.IsMeromorphicUnitAtCusp Λ := by
    rw [h_arg_9361]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_le_7039 (Submodule.smul_mem _ _ (Submodule.subset_span h_loc_11794)))
      (Submodule.subset_span h_loc_6282)
  obtain ⟨r, ξ, h_arg_4017, h_arg_4232, h_arg_9678, hσ⟩ := h_arg_10950 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, h_loc_13578, hχ, ring_hom_ext_of_surjective_mod, hdim⟩ := h_arg_286 n r X U ξ hU h_arg_4017 h_arg_4232
  have hV : V.radial_contraction_and_connected := (h_loc_2020.change (n + 1) X U V 1 hU hUV).1
  have h_loc_24897 : V.regular_real_function (L + (μ : ℝ) • χ) :=
    regular_add_nat_smul h_loc_2020.germ_control_of_bounded_norm hV.1 (regular_function_restrict h_loc_2020.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.boundary_flag_compatible y := h_arg_11538 V 1 hUV
    obtain ⟨h_mem_661, -, -, -, h_arg_1414, -⟩ := h_arg_6877 (n + 1) d X V y hV.1 hyV
    have hβ : V.IsMeromorphicUnitAtCusp (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • exists_bounded_degree_map y) :=
      Submodule.sub_mem _ (meromorphic_unit_at_cusp_of_regular h_loc_24897) (Submodule.smul_mem _ _ (Submodule.subset_span h_mem_661))
    have h_le_1675 : ∀ V' J, V.has_unit_multiplier V' J → 0 ≤ V'.flag_functional (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • exists_bounded_degree_map y) := by
      intro V' J h_loc_6616
      obtain ⟨hV', -, -, h_arg_8218⟩ := h_loc_2020.change (n + 1) X V V' J hV h_loc_6616
      have h_mem_1987 : V'.boundary_flag_compatible y := (h_arg_6877 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J h_loc_6616
      have h_mem_662 : V'.SeparatedBasisData (exists_bounded_degree_map y) := (h_arg_6877 (n + 1) d X V' y hV'.1 h_mem_1987).1
      have h_loc_10129 : V'.regular_real_function (L + (μ : ℝ) • χ) := regular_function_restrict h_loc_2020.change hV h_loc_6616 h_loc_24897
      refine flag_functional_nonneg h_loc_20706 hV'.1 (meromorphic_unit_at_cusp_of_regular h_loc_10129) (Submodule.subset_span h_mem_662) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' h_mem_1987 h_loc_10129 hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨h_arg_2936, h_arg_10903⟩ := h_arg_1414 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((h_loc_2020.germ_control_of_bounded_norm (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (meromorphic_unit_at_cusp_of_regular h_loc_24897)).1.comp
          h_arg_2936.continuousOn fun _ hz => hz
      rw [((h_arg_8218 _ ((E j).proj y) (E j).deg h_arg_10903).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, log_height_linear_family⟩ := h_loc_6143 n X V _ hV hβ (Or.inr h_le_1675) 1 one_pos
    have h_loc_13645 : V.α = U.α := by
      funext x
      simp only [BoundaryClosedFlags.α, h_loc_13578]
    have h_loc_24996 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • exists_bounded_degree_map y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_loc_13645, h_arg_9361]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_loc_24996] at hh
    obtain ⟨g, hg, hgf, h_loc_6259⟩ := ring_hom_ext_of_surjective_mod ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg h_loc_6259
    apply log_height_linear_family
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 h_le_7039
    have hd' : (dim ((U.pull ((E j).proj y)).derivation_coordinate_valuation (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.finrank_adjoin_le_card_of_galois_labels * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α) = U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • U.α) := by
      rw [h_arg_9361, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at h_arg_9678
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.finrank_adjoin_le_card_of_galois_labels * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.finrank_adjoin_le_card_of_galois_labels * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.finrank_adjoin_le_card_of_galois_labels * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left h_arg_9678 h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
