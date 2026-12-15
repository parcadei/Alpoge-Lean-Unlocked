import P.DirectionalValuationData_M17190

noncomputable section

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1)

private lemma meromorphic_unit_at_cusp_of_regular {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {φ : X → ℝ}
    (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma scaled_binomial_bounds (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hei_109 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_loc_13721 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_loc_13721 using 2
    field_simp

private lemma tendsto_normalized_binomial_one (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have height_linear_forms_le : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds height_linear_forms_le ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (scaled_binomial_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (scaled_binomial_bounds n μ hμ).2

private lemma tendsto_regular_function_at_boundary (h_loc_6598 : flag_density_monotonicity) (h_loc_16461 : continuous_chart_condition_3) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2)) (L : X → ℝ) (hU : U.radial_contraction_and_connected) (hy : U.boundary_flag_compatible y)
    (hL : U.regular_real_function L) :
    Tendsto (fun t : ℝ => U.compact_chart_density_gluing (L - (1 / 2 - t) • exists_bounded_degree_map y)) (𝓝 0) (𝓝 (U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y))) := by
  have hψ : U.IsMeromorphicUnitAtCusp (exists_bounded_degree_map y) := Submodule.subset_span (h_loc_16461 (n + 1) d X U y hU.1 hy).1
  have h_le_7039 : U.IsMeromorphicUnitAtCusp L := meromorphic_unit_at_cusp_of_regular hL
  have hB : ∀ k, U.IsMeromorphicUnitAtCusp ((![L, exists_bounded_degree_map y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [h_le_7039, hψ]
  have hlip := (h_loc_6598 n X (Fin 2) U ![L, exists_bounded_degree_map y] hU hB).1
  have h_loc_16179 : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.compact_chart_density_gluing (L - (1 / 2 - t) • exists_bounded_degree_map y)) =
      (fun x : Fin 2 → ℝ => U.compact_chart_density_gluing (∑ k, x k • (![L, exists_bounded_degree_map y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp h_loc_16179).tendsto 0
  rw [← key] at h
  simpa using h

private lemma BoundaryClosedFlags.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : BoundaryClosedFlags X n} {π : X' → X} (hπ : U.Isc_100 π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have eva_108 : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := eva_108
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma boundary_flag_condition_1.pull (hcover : padic_subfield_polynomial_continuity) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : BoundaryClosedFlags X n} {π : X' → X} (hU : U.radial_contraction_condition) (hπ : U.Isc_100 π e) {y : X → Space_1 d}
    (hy : boundary_flag_condition_1 U y m) : boundary_flag_condition_1 (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem differentiability_estimate : wronskian_bounds_of_chart_conditions := by
  intro exists_bihomogeneous_coordinates tower_1 _ continuous_differential_condition_24 continuous_derivative_bound differential_continuity_3 exists_alg_equiv_of_power_mem differential_continuity_6 n d m₀ X ι _ _ U y b L h_loc_8305 hopen h_loc_16461 hind hint η hη
  obtain ⟨E, hE⟩ := tower_1 d
  have h_loc_11416 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) <
        U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_normalized_binomial_one n).mul_const (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_loc_21540⟩ := h_loc_11416.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (scaled_binomial_bounds n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, h_le_6700⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have h_loc_23123 : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.compact_chart_density_gluing (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • exists_bounded_degree_map y) <
      U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_regular_function_at_boundary continuous_derivative_bound differential_continuity_3 U y (L i) h_loc_8305 h_loc_16461 (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, h_subset_68⟩ := h_loc_23123.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, h_arg_5120, h_arg_14737, h_arg_8835, h_arg_4323, h_arg_909⟩ := exists_alg_equiv_of_power_mem (n + 1) d m X U y h_loc_8305 hopen h_loc_16461 hm
  obtain ⟨hψ, -, -, -, -, positive_matrix_family_data⟩ := differential_continuity_3 (n + 1) d X U y h_loc_8305.1 h_loc_16461
  obtain ⟨h_loc_19892, h_arg_3770⟩ := positive_matrix_family_data X₁ π₁ e₁ h_arg_5120 h_arg_14737
  obtain ⟨-, -, -, -, h_arg_3330, -, -, -, -, hcomp⟩ := exists_bihomogeneous_coordinates.cover (n + 1) X X₁ U π₁ e₁ h_loc_8305.1 h_arg_5120
  have h_loc_15116 : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := BoundaryClosedFlags.Indep.pull h_arg_5120 he₁ hind
  have h_loc_8142 : ∀ i, (U.pull π₁).regular_real_function (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, h_arg_3330 B hB, h_arg_3330 B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_arg_8028
  have complex_coordinates : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => differential_continuity_6 n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE h_arg_8835
    h_loc_19892 h_loc_15116 (h_loc_8142 i) hμ hm h_arg_909 η' complex_coordinates).exists
  obtain ⟨-, -, -, -, h_arg_12818, -⟩ := differential_continuity_3 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) h_arg_8835.1 h_loc_19892
  have h_loc_16685 := (h_arg_12818 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ h_loc_16685, h_arg_3770 (E j) h_arg_4323,
    boundary_flag_condition_1.pull exists_bihomogeneous_coordinates.cover h_arg_8835.1 h_loc_16685 h_arg_909, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (L i - c • exists_bounded_degree_map y) :=
    Submodule.sub_mem _ (meromorphic_unit_at_cusp_of_regular (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁)) ≤ e₁ * U.compact_chart_density_gluing (L i - c • exists_bounded_degree_map y) :=
    continuous_differential_condition_24 n X X₁ U π₁ e₁ (L i - c • exists_bounded_degree_map y) h_loc_8305 h_arg_5120 h_loc_3113
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).derivation_coordinate_valuation (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have h_loc_6423 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_arg_8028]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁)) ≤
      e₁ * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.compact_chart_density_gluing (L i - c • exists_bounded_degree_map y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.compact_chart_density_gluing (L i - c • exists_bounded_degree_map y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_subset_68 i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η / 3) := by
          rw [mul_add, h_le_6700]
      _ ≤ e₁ * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [h_loc_21540 i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).derivation_coordinate_valuation (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).compact_chart_density_gluing (L i ∘ π₁ - c • exists_bounded_degree_map (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [h_loc_6423]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η) := by
        push_cast
        ring

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
