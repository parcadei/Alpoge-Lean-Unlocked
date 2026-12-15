import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma separated_basis_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {B : X → ℝ}
    (hB : U.SeparatedBasisData B) (k : ℕ) : U.SeparatedBasisData ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, log_height_add_le_of_finrank_le, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact log_height_add_le_of_finrank_le _ _ ih hB

private lemma regular_real_function_add (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ ψ : X → ℝ}
    (hφ : U.regular_real_function φ) (hψ : U.regular_real_function ψ) : U.regular_real_function (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', log_height_add_le_of_finrank_le _ _ hB hC, log_height_add_le_of_finrank_le _ _ hB' hC', by abel⟩

private lemma regular_real_function_nat_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.regular_real_function φ) (k : ℕ) : U.regular_real_function ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', separated_basis_nat_smul hM hU hB k, separated_basis_nat_smul hM hU hB' k,
    smul_sub _ _ _⟩

private lemma regular_real_function_int_smul (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ : X → ℝ}
    (hφ : U.regular_real_function φ) (k : ℤ) : U.regular_real_function ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', separated_basis_nat_smul hM hU hB j, separated_basis_nat_smul hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, separated_basis_nat_smul hM hU hB' j, separated_basis_nat_smul hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma meromorphic_unit_at_cusp_of_regular {U : BoundaryClosedFlags X n} {φ : X → ℝ} (hφ : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma regular_integer_combination (hM : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {ψ κ : X → ℝ}
    (hψ : U.regular_real_function ψ) (hκ : U.regular_real_function κ) (v : ℤ × ℤ × ℤ) : U.regular_real_function (U.exists_iterate_close_to_constant ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.regular_real_function U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact regular_real_function_add hM hU (regular_real_function_add hM hU (regular_real_function_int_smul hM hU hα' _)
    (regular_real_function_int_smul hM hU hψ _)) (regular_real_function_int_smul hM hU hκ _)

end Weights

private lemma integer_combination_smul {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.exists_iterate_close_to_constant ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.exists_iterate_close_to_constant ψ κ v := by
  simp only [BoundaryClosedFlags.exists_iterate_close_to_constant, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma iterate_fwd_diff_cast_div (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_mono_1 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem ring_measure_principle : tag_angle_of_witt_and_residue := by
  intro l lie_102 finite_condition_of_radial_contraction discriminant_and_growth_bounds deep dedekind_domain_result n m M X _ A U V ψ κ θ v hD h_arg_7052 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, log_height_linear_family⟩ := h_arg_7052
  have h_loc_16602 : U.radial_contraction_and_connected := hD.matrix_bound_of_analytic_bound
  have hUs : U.radial_contraction_condition := h_loc_16602.1
  obtain ⟨-, -, -, -, -, h_loc_12974, h_loc_1831, -, h_arg_12973⟩ := l.germ_control_of_bounded_norm (n + 1) X U hUs
  obtain ⟨c, h_mem_738, h_loc_15578⟩ := hD.free
  have h_loc_20484 : U.SeparatedBasisData ((c : ℝ) • U.α) := separated_basis_nat_smul l.germ_control_of_bounded_norm hUs h_loc_1831 c
  have hκ : U.regular_real_function κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_mem_738, h_loc_20484, (add_sub_cancel_right _ _).symm⟩
  have h_loc_14175 : U.regular_real_function ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_loc_15578, h_loc_20484, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.IsMeromorphicUnitAtCusp ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (meromorphic_unit_at_cusp_of_regular h_loc_14175)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have h_loc_22623 : U.regular_real_function (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) := regular_integer_combination l.germ_control_of_bounded_norm hUs h_loc_14175 hκ v
  obtain ⟨h_loc_14454, h_arg_11362, h_loc_3039, h_arg_8294⟩ := l.change (n + 1) X U V J h_loc_16602 hUV
  have hVs : V.radial_contraction_condition := h_loc_14454.1
  obtain ⟨-, -, -, -, -, -, h_loc_21258, -, h_arg_11021⟩ := l.germ_control_of_bounded_norm (n + 1) X V hVs
  obtain ⟨T, I, -, h_mem_894, h_mem_1980, -⟩ := finite_condition_of_radial_contraction.common (n + 1) X U V V J J h_loc_16602 hUV hUV
  obtain ⟨-, -, h_loc_10301, h_arg_130⟩ := l.change (n + 1) X V T I h_loc_14454 h_mem_1980
  have hle_126 : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).derivation_coordinate_valuation ((κ + ((i : ℕ) : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.compact_chart_density_gluing (κ + ((i : ℕ) : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ h_loc_16602 hD.bound hD.meromorphic_continuity hψ
      (regular_real_function_add l.germ_control_of_bounded_norm hUs hκ (regular_real_function_nat_smul l.germ_control_of_bounded_norm hUs h_loc_22623 i)) η hη
  have h_le_2615 := dedekind_domain_result n X A U V J κ θ h_loc_16602 hκ hD.boundary.1 hD.derivation_estimate_of_squarefree hD.finite hUV η hη
  obtain ⟨j, hdj, h_arg_7980⟩ := ((Filter.eventually_all.2 hle_126).and h_le_2615).exists
  obtain ⟨h_lt_18, h_arg_10676, -⟩ := discriminant_and_growth_bounds X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.Isc_100 π e := h_arg_10676 (n + 1) U
  obtain ⟨h_arg_12259, -, -, -, h_arg_12468⟩ := h_arg_8294 _ π e hcov
  obtain ⟨h_arg_9137, -, -, -, h_loc_6308⟩ := h_arg_130 _ π e h_arg_12259
  obtain ⟨hWs, h_le_1, -⟩ := l.cover (n + 1) X _ V π e hVs h_arg_12259
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := by exact_mod_cast h_lt_18
  refine ⟨fun k => (((dim ((V.pull π).exists_spanning_families_of_power_bound ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨eva_108, -, -, -, -, h_loc_18970⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_loc_23649, -, -, -⟩ := l.germ_control_of_bounded_norm (n + 1) _ (V.pull π) hWs
    have h_loc_23519 := lie_102.differentiability_condition_20 n _ (V.pull π) 0 hWs h_loc_23649
    obtain ⟨L, coefficient_norm_4, hL2, period_coordinates_2⟩ := (h_loc_23519.and ((h_loc_18970 _ (V.pull π) hWs).and h_arg_7980)).exists
    obtain ⟨hCs, h_mem_1820, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_loc_13822, -, -, -⟩ := l.germ_control_of_bounded_norm 1 _ ((V.pull π).exists_branched_fibers_and_pullback L) hCs
    have analytic_geometry : ((V.pull π).exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have h_loc_16907 := coefficient_norm_4 k hk
    simp only [zero_add] at h_loc_16907
    have h_loc_4634 := lie_102.chart_compatibility _ ((V.pull π).exists_branched_fibers_and_pullback L) 0 k hCs h_loc_13822 hk
    simp only [zero_add] at h_loc_4634
    rw [iterate_fwd_diff_cast_div (fun i => (dim ((V.pull π).exists_spanning_families_of_power_bound ((i : ℝ) • (V.pull π).α)) : ℤ)), h_loc_16907,
      Int.cast_natCast, h_loc_4634, analytic_geometry, h_mem_1820, h_le_1, le_div_iff₀ lie_bracket_eq_zero_of_ne]
    have h_loc_326 := period_coordinates_2
    push_cast at h_loc_326 ⊢
    nlinarith
  · intro k hk
    have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have h_loc_25214 : V.SeparatedBasisData U.α := h_arg_11362 _ h_loc_1831
    have hφ : V.IsMeromorphicUnitAtCusp (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_loc_21258) (Submodule.smul_mem _ t (Submodule.subset_span h_loc_25214))
    have h_loc_2874 := (finite_condition_of_radial_contraction.weierstrass_ratio_bound n X V h_loc_14454).2.2 U.α h_loc_25214 t
    have hhom := (finite_condition_of_radial_contraction.differential_continuity_4 n X V _ h_loc_14454 hφ).2.1 k matrix_comparison_of_local_data
    have h_loc_22205 := (finite_condition_of_radial_contraction.differential_continuity_12 n X V T I _ h_loc_14454 h_mem_1980 (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have h_loc_9384 : T.α = U.α := by
      funext x
      simp only [BoundaryClosedFlags.α, h_mem_894]
    have h_loc_15038 : V.IsMeromorphicUnitAtCusp ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_loc_21258)
    have h_loc_12512 := finite_condition_of_radial_contraction.lowerBound n e X _ T π ((k : ℝ) • V.α) (h_mem_1980.1) h_arg_9137 (h_loc_10301 _ h_loc_15038)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_arg_11021 _ h_loc_15038).1.comp h_arg_12259.1.continuousOn fun _ hx => hx)
    rw [(h_loc_6308 _ hcont).2.2.1] at h_loc_12512
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [h_loc_9384, smul_add, smul_smul, ht, mul_div_cancel₀ _ matrix_comparison_of_local_data.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_loc_22205, hhom] at h_loc_12512
    have key : (k : ℝ) ^ (n + 1) * (V.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * V.flag_functional U.α)) =
        (k : ℝ) ^ (n + 1) * V.finrank_adjoin_le_card_of_galois_labels - (2 * n + 4) * k ^ n * ((n + 1) * V.flag_functional U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have ten_101 : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ lie_bracket_eq_zero_of_ne, ← key]
    have := mul_le_mul_of_nonneg_left h_loc_2874 ten_101
    have hdim : (((V.pull π).exists_spanning_families_of_power_bound (((k : ℝ) • V.α) ∘ π))) = (V.pull π).exists_spanning_families_of_power_bound ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_loc_12512
    nlinarith
  · intro k h_le_3868
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have h_loc_17826 : U.IsMeromorphicUnitAtCusp (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) := meromorphic_unit_at_cusp_of_regular h_loc_22623
    have h_loc_15038 : V.IsMeromorphicUnitAtCusp ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_loc_21258)
    have hβ : V.IsMeromorphicUnitAtCusp (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (h_loc_3039 _ h_loc_17826) (Submodule.subset_span h_loc_21258)
    have hmul := (finite_condition_of_radial_contraction.differential_continuity_9 (n + 1) X _ V π e ((k : ℝ) • V.α) (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v - V.α) h k h_loc_14454
      h_arg_12259 h_loc_15038 hβ hh log_height_linear_family).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_arg_12973 _ (Submodule.smul_mem _ _ h_loc_17826)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_arg_12468 _ hcont).2.2.1] at hmul
    have hsub := hD.evaluation_at_injective_places ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [integer_combination_smul] at hsub
    obtain ⟨h_arg_13678, -, -, -, -, h_arg_7835, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have h_loc_14344 : U.IsMeromorphicUnitAtCusp (κ + (k : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (meromorphic_unit_at_cusp_of_regular hκ) (Submodule.smul_mem _ _ h_loc_17826)
    have := ((l.module_condition (n + 1) _ (U.pull π) h_arg_13678).2 _ (h_arg_7835 _ h_loc_14344)).2.1
    have hle : dim ((V.pull π).exists_spanning_families_of_power_bound ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).derivation_coordinate_valuation ((κ + (k : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (dim_mono_1 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).exists_spanning_families_of_power_bound ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.compact_chart_density_gluing (κ + (k : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ lie_bracket_eq_zero_of_ne]
    linarith

end w_arith.PolynomialLinearAlgebra_1.Core
