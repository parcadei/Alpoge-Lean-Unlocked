import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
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

private lemma regular_lattice_witness (hM : meromorphic_differential_condition) {d : ℕ} {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {y : X → Space_1 d}
    {κ : X → ℝ} (hψ : U.SeparatedBasisData (exists_bounded_degree_map y)) (hκ : U.regular_real_function κ) (v : ℤ × ℤ × ℤ) : U.regular_real_function (U.exists_simultaneous_valuation_witness y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.regular_real_function U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.regular_real_function (exists_bounded_degree_map y) := ⟨exists_bounded_degree_map y, 0, hψ, hz, (sub_zero _).symm⟩
  exact regular_real_function_add hM hU (regular_real_function_add hM hU (regular_real_function_int_smul hM hU hα' _)
    (regular_real_function_int_smul hM hU hψ' _)) (regular_real_function_int_smul hM hU hκ _)

end Weights

private lemma lattice_witness_nat_mul {X : Type} {n d : ℕ} (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.exists_simultaneous_valuation_witness y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.exists_simultaneous_valuation_witness y κ v := by
  simp only [BoundaryClosedFlags.exists_simultaneous_valuation_witness, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma iterate_fwd_diff_cast_div (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_mono_1 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem core_of_valuation_conditions : valuation_extension_condition_5 := by
  intro l lie_102 common differential_continuity_9 differential_continuity_4 differential_continuity_12 weierstrass_ratio_bound lowerBound differential_continuity_3 deep dedekind_domain_result n d M X _ U V y κ v
    hD h_arg_7052 η hη
  obtain ⟨h_loc_16602, hopen, h_loc_16461, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, log_height_linear_family⟩ := h_arg_7052
  have hUs : U.radial_contraction_condition := h_loc_16602.1
  obtain ⟨-, -, -, -, -, h_loc_12974, h_loc_1831, -, h_arg_12973⟩ := l.germ_control_of_bounded_norm (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := differential_continuity_3 (n + 1) d X U y hUs h_loc_16461
  have hκ : U.regular_real_function κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, separated_basis_nat_smul l.germ_control_of_bounded_norm hUs h_loc_1831 c,
      (add_sub_cancel_right _ _).symm⟩
  have h_loc_22623 : U.regular_real_function (U.exists_simultaneous_valuation_witness y κ v) := regular_lattice_witness l.germ_control_of_bounded_norm hUs hψ hκ v
  obtain ⟨h_loc_14454, h_arg_11362, h_loc_3039, h_arg_8294⟩ := l.change (n + 1) X U V J h_loc_16602 hUV
  have hVs : V.radial_contraction_condition := h_loc_14454.1
  obtain ⟨-, -, -, -, -, -, h_loc_21258, -, h_arg_11021⟩ := l.germ_control_of_bounded_norm (n + 1) X V hVs
  obtain ⟨T, I, -, h_mem_894, h_mem_1980, -⟩ := common (n + 1) X U V V J J h_loc_16602 hUV hUV
  obtain ⟨-, -, h_loc_10301, h_arg_130⟩ := l.change (n + 1) X V T I h_loc_14454 h_mem_1980
  set g := V.flag_functional (exists_aeval_compatible_specialization y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, hle_126⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.exists_simultaneous_valuation_witness y κ v) h_loc_16602 hopen h_loc_16461
      hind (fun i => regular_real_function_add l.germ_control_of_bounded_norm hUs hκ (regular_real_function_nat_smul l.germ_control_of_bounded_norm hUs h_loc_22623 i)) η hη
  obtain ⟨h_arg_12259, -, -, -, h_arg_12468⟩ := h_arg_8294 X' π e hcov
  obtain ⟨h_arg_9137, -, -, -, h_loc_6308⟩ := h_arg_130 X' π e h_arg_12259
  obtain ⟨hWs, h_le_1, -⟩ := l.cover (n + 1) X X' V π e hVs h_arg_12259
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).exists_spanning_families_of_power_bound ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨eva_108, -, -, -, -, h_loc_18970⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_loc_23649, -, -, -⟩ := l.germ_control_of_bounded_norm (n + 1) X' (V.pull π) hWs
    have h_loc_23519 := lie_102.differentiability_condition_20 n X' (V.pull π) 0 hWs h_loc_23649
    have h_le_2615 := dedekind_domain_result n d m' e X X' U V J y κ π h_loc_16602 h_loc_16461 hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, coefficient_norm_4, hL2, period_coordinates_2⟩ := (h_loc_23519.and ((h_loc_18970 X' (V.pull π) hWs).and h_le_2615)).exists
    obtain ⟨hCs, h_mem_1820, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_loc_13822, -, -, -⟩ := l.germ_control_of_bounded_norm 1 X' ((V.pull π).exists_branched_fibers_and_pullback L) hCs
    have analytic_geometry : ((V.pull π).exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have h_le_6433 : 2 * g / m' ≤ η := by
      have h_ne_zero_258 : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ h_ne_zero_258]
      nlinarith [le_abs_self g]
    intro m hm
    have h_loc_17224 := coefficient_norm_4 m hm
    simp only [zero_add] at h_loc_17224
    have h_loc_4634 := lie_102.chart_compatibility X' ((V.pull π).exists_branched_fibers_and_pullback L) 0 m hCs h_loc_13822 hm
    simp only [zero_add] at h_loc_4634
    rw [iterate_fwd_diff_cast_div (fun k => (dim ((V.pull π).exists_spanning_families_of_power_bound ((k : ℝ) • (V.pull π).α)) : ℤ)), h_loc_17224,
      Int.cast_natCast, h_loc_4634, analytic_geometry, h_mem_1820, h_le_1, le_div_iff₀ lie_bracket_eq_zero_of_ne]
    have h_loc_326 := period_coordinates_2
    push_cast at h_loc_326 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h_le_6433 lie_bracket_eq_zero_of_ne.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have h_loc_25214 : V.SeparatedBasisData U.α := h_arg_11362 _ h_loc_1831
    have hφ : V.IsMeromorphicUnitAtCusp (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_loc_21258) (Submodule.smul_mem _ t (Submodule.subset_span h_loc_25214))
    have h_loc_2874 := (weierstrass_ratio_bound n X V h_loc_14454).2.2 U.α h_loc_25214 t
    have hhom := (differential_continuity_4 n X V _ h_loc_14454 hφ).2.1 m hm0
    have h_loc_22205 := (differential_continuity_12 n X V T I _ h_loc_14454 h_mem_1980 (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have h_loc_9384 : T.α = U.α := by
      funext x
      simp only [BoundaryClosedFlags.α, h_mem_894]
    have h_loc_3861 : V.IsMeromorphicUnitAtCusp ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_loc_21258)
    have h_loc_12512 := lowerBound n e X X' T π ((m : ℝ) • V.α) (h_mem_1980.1) h_arg_9137 (h_loc_10301 _ h_loc_3861)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_arg_11021 _ h_loc_3861).1.comp h_arg_12259.1.continuousOn fun _ hx => hx)
    rw [(h_loc_6308 _ hcont).2.2.1] at h_loc_12512
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [h_loc_9384, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_loc_22205, hhom] at h_loc_12512
    have key : (m : ℝ) ^ (n + 1) * (V.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * V.flag_functional U.α)) =
        (m : ℝ) ^ (n + 1) * V.finrank_adjoin_le_card_of_galois_labels - (2 * n + 4) * m ^ n * ((n + 1) * V.flag_functional U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have ten_101 : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ lie_bracket_eq_zero_of_ne, ← key]
    have := mul_le_mul_of_nonneg_left h_loc_2874 ten_101
    have hdim : (((V.pull π).exists_spanning_families_of_power_bound (((m : ℝ) • V.α) ∘ π))) = (V.pull π).exists_spanning_families_of_power_bound ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_loc_12512
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := hle_126 ⟨m, by omega⟩
    simp only at hb
    have h_loc_17826 : U.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v) := meromorphic_unit_at_cusp_of_regular h_loc_22623
    have h_loc_3861 : V.IsMeromorphicUnitAtCusp ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_loc_21258)
    have hβ : V.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v - V.α) :=
      Submodule.sub_mem _ (h_loc_3039 _ h_loc_17826) (Submodule.subset_span h_loc_21258)
    have hmul := (differential_continuity_9 (n + 1) X X' V π e ((m : ℝ) • V.α) (U.exists_simultaneous_valuation_witness y κ v - V.α) h m h_loc_14454 h_arg_12259 h_loc_3861 hβ hh
      log_height_linear_family).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.exists_simultaneous_valuation_witness y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_arg_12973 _ (Submodule.smul_mem _ _ h_loc_17826)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_arg_12468 _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [lattice_witness_nat_mul] at hsub
    obtain ⟨h_arg_13678, -, -, -, -, h_arg_7835, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have h_loc_14344 : U.IsMeromorphicUnitAtCusp (κ + (m : ℝ) • U.exists_simultaneous_valuation_witness y κ v) :=
      Submodule.add_mem _ (meromorphic_unit_at_cusp_of_regular hκ) (Submodule.smul_mem _ _ h_loc_17826)
    have := ((l.module_condition (n + 1) X' (U.pull π) h_arg_13678).2 _ (h_arg_7835 _ h_loc_14344)).2.1
    have hle : dim ((V.pull π).exists_spanning_families_of_power_bound ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).derivation_coordinate_valuation ((κ + (m : ℝ) • U.exists_simultaneous_valuation_witness y κ v) ∘ π)) :=
      hmul.trans (dim_mono_1 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).exists_spanning_families_of_power_bound ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.compact_chart_density_gluing (κ + (m : ℝ) • U.exists_simultaneous_valuation_witness y κ v - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ lie_bracket_eq_zero_of_ne]
    linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
