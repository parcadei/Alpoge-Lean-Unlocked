import P.DirectionalValuationData_M17190

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma separated_basis_of_unit_multiplier {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hV : U.has_unit_multiplier V J) {B : X → ℝ}
    (hB : U.SeparatedBasisData B) : V.SeparatedBasisData B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, h_mem_2487, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [h_mem_2487] at hx
  exact hx.1

private lemma exists_separated_basis_expansion {U : BoundaryClosedFlags X n} (hα : U.SeparatedBasisData U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.IsMeromorphicUnitAtCusp (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.SeparatedBasisData (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma flag_functional_sum_smul (h_arg_14158 : finrank_span_pow_bound_by_trdeg) {V : BoundaryClosedFlags X (n + 1)} (hV : V.radial_contraction_condition) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.IsMeromorphicUnitAtCusp (F k)) (a : κ → ℝ) :
    V.flag_functional (∑ k, a k • F k) = ∑ k, a k * V.flag_functional (F k) := by
  classical
  have hL := (h_arg_14158 n X V hV).1
  have h_loc_3113 : ∀ s : Finset κ, V.IsMeromorphicUnitAtCusp (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.flag_functional (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.flag_functional (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (h_loc_3113 s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sum_add_single_smul {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma separated_basis_reduction (h_subset_62 : directional_differentiability_condition) (hSB : flag_density_lower_bound_of_lift) (h_mem_1520 : differentiable_map_condition_2) (h_loc_7240 : rational_shadow_condition)
    {U : BoundaryClosedFlags X (n + 1)} (hU : U.radial_contraction_and_connected) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.SeparatedBasisData (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.compact_chart_density_gluing (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.has_unit_multiplier V J ∧
            b = fun k => c * V.flag_functional (F k)} := by
  have h_loc_3113 : ∀ y : κ → ℝ, U.IsMeromorphicUnitAtCusp (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have exists_square_parameter_configuration : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.compact_chart_density_gluing (∑ j, y j • F j) ≤ U.compact_chart_density_gluing (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := h_subset_62 n X U _ hU (h_loc_3113 y)
    rw [sum_add_single_smul]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.compact_chart_density_gluing (∑ j, y j • F j) ≤
        U.compact_chart_density_gluing (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (exists_square_parameter_configuration _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine h_loc_7240 κ k₀ _ _ (fun y => (h_subset_62 n X U _ hU (h_loc_3113 y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sum_add_single_smul, hk₀] using (h_subset_62 n X U _ hU (h_loc_3113 y)).2.2.1
  · obtain ⟨V, l, hl, h_arg_7052, hvol⟩ := h_mem_1520 n X U _ hU (h_loc_3113 y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.flag_functional (F i) / (l : ℝ) ^ n,
      ⟨V, h_arg_7052.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, h_arg_7052.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (h_loc_3113 y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      h_arg_7052
    have wed_100 : U.compact_chart_density_gluing (∑ k, y k • F k) ≤ V.finrank_adjoin_le_card_of_galois_labels / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sum_add_single_smul, sum_add_single_smul, hk₀]
    linarith

theorem continuous_derivative_criterion : differentiable_parametrization_condition := by
  intro h_loc_2020 h_subset_62 h_arg_14158 hSB h_mem_1520 h_loc_7240 h_arg_13057 n X ι _ _ U B hU hB
  have hα : U.SeparatedBasisData U.α := (h_loc_2020.germ_control_of_bounded_norm (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := exists_separated_basis_expansion hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.compact_chart_density_gluing (∑ i, x i • B i)) = (fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (separated_basis_reduction h_subset_62 hSB h_mem_1520 h_loc_7240 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ exists_weighted_homogeneous_monic_relation
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      exists_separated_basis_expansion hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨h_arg_10671, has_deriv_at_radial_eval⟩ := separated_basis_reduction h_subset_62 hSB h_mem_1520 h_loc_7240 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have h_loc_3113 : ∀ y : κ → ℝ, U.IsMeromorphicUnitAtCusp (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := h_arg_13057 κ (fun y : κ → ℝ => U.compact_chart_density_gluing (∑ k, y k • F k)) (c 1) h_arg_10671
      (fun y => (h_subset_62 n X U _ hU (h_loc_3113 y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := has_deriv_at_radial_eval y hy hd
    set D := {b | ∃ (V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.has_unit_multiplier V J ∧
      b = fun k => a * V.flag_functional (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have h_loc_20087 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.flag_functional (F k))
      rw [show ∑ k, c 1 k * (a * V.flag_functional (F k)) = a * ∑ k, c 1 k * V.flag_functional (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← flag_functional_sum_smul h_arg_14158 hch.1 F (fun k => Submodule.subset_span (separated_basis_of_unit_multiplier hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (exists_weighted_homogeneous_monic_relation V J hch)
    have h1 := closure_minimal h_loc_20087 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
