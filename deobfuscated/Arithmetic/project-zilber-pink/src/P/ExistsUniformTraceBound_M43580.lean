module

public import P.Cone_M52225

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : Fin_101.{0} K}

variable (p) in
structure ClosedPairingCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (projective_residue_value_3 z (exists_intermediate_field_with_indep_generators p s), projective_residue_value_3 z' (exists_intermediate_field_with_indep_generators p s)) ∈ 𝒦

theorem measure_hom_of_singleton_bound (φ : M.toint_102.Hom N.toint_102)
    (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    projective_residue_value_3 (fun v => Fin_101.map_mem_cone_of_maps_generators φ h (z v)) t = Fin_101.map_mem_cone_of_maps_generators φ h (projective_residue_value_3 z t) :=
  measure_hom_of_singleton_bounds (N := Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (z := fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      (s := t) p φ h

private theorem support_not_subset_range_of_ne_zero {v : finite_coordinate_space p} {i l : ℕ} (wed_100 : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 wed_100))))

private theorem standard_vector_apply (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem coordinate_eq_zero_of_support_lt {d : finite_coordinate_space p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    indexed_coordinate_functional p i d = 0 := by
  by_contra h
  exact support_not_subset_range_of_ne_zero (i := i) (l := i) (by simpa [indexed_coordinate_functional] using h) le_rfl hi

private theorem linear_independent_of_coordinate_zero {d : finite_coordinate_space p} {i : ℕ} (h₀ : d ≠ 0) (hd : indexed_coordinate_functional p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, coordinate_functional_apply_basis] using congrArg (indexed_coordinate_functional p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem le_support_basis_add_smul {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [standard_vector_apply, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace ClosedPairingCone

variable {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦)

include h_loc_5357

theorem exi_108 (φ : M'.toint_102.Hom M.toint_102)
    (h : ∀ A : M'.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit A) = Fin_101.eta_100 A)
    (ψ : N'.toint_102.Hom N.toint_102) (k : ∀ A : N'.Sub Unit, Fin_101.eta_100 (M := N) (ψ.app Unit A) = Fin_101.eta_100 A) :
    ClosedPairingCone p {x : M'.F × N'.F | (Fin_101.map_mem_cone_of_maps_generators φ h x.1, Fin_101.map_mem_cone_of_maps_generators ψ k x.2) ∈ 𝒦} := by
  refine ⟨h_loc_5357.closed.preimage (((Fin_101.isometry_cone_map φ h).continuous.comp continuous_fst).prodMk
    ((Fin_101.isometry_cone_map ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, Fin_101.map_cone_smul] using h_loc_5357.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, Fin_101.map_binary_sum] using h_loc_5357.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, measure_hom_of_singleton_bound] using
      h_loc_5357.fib (fun v => Fin_101.map_mem_cone_of_maps_generators φ h (z v)) (fun v => Fin_101.map_mem_cone_of_maps_generators ψ k (z' v)) s hz

theorem inductive_mean_pair_mem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (inductive_mean x n, inductive_mean y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [inductive_mean, inductive_mean, MetricCone.geodesic_eq_weighted_pair _ _ ht, MetricCone.geodesic_eq_weighted_pair _ _ ht]
    exact h_loc_5357.box (_ • inductive_mean x n, _ • inductive_mean y n) (h_loc_5357.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (h_loc_5357.smul _ _ (h (n + 1)))

theorem mem_of_inductive_mean_limits {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (inductive_mean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (inductive_mean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := h_loc_5357.smul 2 _ (h_loc_5357.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (inductive_mean_pair_mem h_loc_5357 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}

theorem arithmeticAction_1 (g g' : residue_linear_subgroup p) : ClosedPairingCone p {x : M.F × N.F | (a.adjoint_sub_eq_smul_imaginary_unit g x.1, b.adjoint_sub_eq_smul_imaginary_unit g' x.2) ∈ 𝒦} :=
  h_loc_5357.exi_108 _ (a.eta_100 g Unit) _ (b.eta_100 g' Unit)

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
  (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X')

include hM hN

theorem transformed_pair_mem (g : residue_linear_subgroup p) (hF : ∀ s, (X.F (g.1 (projective_line_vector_1 s)), X'.F (g.1 (projective_line_vector_1 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (chart_action_reindex g (projective_functional s)), X'.H (chart_action_reindex g (projective_functional s))) ∈ 𝒦) (γ s) :
    (a.adjoint_sub_eq_smul_imaginary_unit g ((B.frame_vanishing_and_independence γ).change_box_modulus s), b.adjoint_sub_eq_smul_imaginary_unit g ((B'.frame_vanishing_and_independence γ).change_box_modulus s)) ∈ 𝒦 := by
  have hg := arithmeticAction_1 h_loc_5357 (a := a) (b := b) g g
  have h_loc_1720 : ∀ s, (X.change_box_modulus s, X'.change_box_modulus s) ∈ {x : M.F × N.F | (a.adjoint_sub_eq_smul_imaginary_unit g x.1, b.adjoint_sub_eq_smul_imaginary_unit g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (projective_line_vector_1 s), X'.F (projective_line_vector_1 s))
      (by change (a.adjoint_sub_eq_smul_imaginary_unit g _, b.adjoint_sub_eq_smul_imaginary_unit g _) ∈ 𝒦
          rw [X.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s), X'.equivariant_on_nonzero g _ (basis_add_smul_ne_zero s)]; exact hF s)
      (X.H (projective_functional s), X'.H (projective_functional s))
      (by change (a.adjoint_sub_eq_smul_imaginary_unit g _, b.adjoint_sub_eq_smul_imaginary_unit g _) ∈ 𝒦
          rw [X.dual_equivariant g _ (projective_point_condition_2 s), X'.dual_equivariant g _ (projective_point_condition_2 s)]; exact hH s))
  exact FundamentalIntervalMeasure.normalized_action_pair_condition hM hN B B' _ hg.closed hg.smul hg.box h_loc_1720
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (h_loc_1720 v)) γ s

theorem valuation_comparison_of_linear_forms (g : residue_linear_subgroup p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 s)), X'.F ((g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional s)), X'.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional s))) ∈ 𝒦)
    (γ) : ((B.frame_vanishing_and_independence γ).F (g.1 (e p 0)), (B'.frame_vanishing_and_independence γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.frame_vanishing_and_independence γ).H (chart_action_reindex g (indexed_coordinate_functional p 0)), (B'.frame_vanishing_and_independence γ).H (chart_action_reindex g (indexed_coordinate_functional p 0))) ∈ 𝒦 := by
  have hg := arithmeticAction_1 h_loc_5357 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.frame_vanishing_and_independence γ).elementary_transform_equivariance n
  obtain ⟨hf', hh'⟩ := (B'.frame_vanishing_and_independence γ).elementary_transform_equivariance n
  have h_loc_17868 := mem_of_inductive_mean_limits hg ?_ hf hf'
  have h_loc_16081 := mem_of_inductive_mean_limits hg ?_ hh hh'
  · change (a.adjoint_sub_eq_smul_imaginary_unit g _, b.adjoint_sub_eq_smul_imaginary_unit g _) ∈ 𝒦 at h_loc_17868 h_loc_16081
    rw [EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g _ (exponent_ne_zero_1 0), EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g _ (exponent_ne_zero_1 0)] at h_loc_17868
    rw [EquivariantVectorCovectorFamily.dual_equivariant _ g _ (coordinate_functional_condition 0), EquivariantVectorCovectorFamily.dual_equivariant _ g _ (coordinate_functional_condition 0)] at h_loc_16081
    exact ⟨h_loc_17868, h_loc_16081⟩
  all_goals
    intro l
    change (a.adjoint_sub_eq_smul_imaginary_unit g _, b.adjoint_sub_eq_smul_imaginary_unit g _) ∈ 𝒦
    rw [← AdmissibleSubobjectAction.action_mul_apply_1, ← AdmissibleSubobjectAction.action_mul_apply_1]
    exact transformed_pair_mem h_loc_5357 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end ClosedPairingCone

theorem ClosedPairingCone.exi_114 {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦) {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
    {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N} [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a}
    {X' : EquivariantVectorCovectorFamily b} (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X') {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p}
    (hφ : etale_chart_condition p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - indexed_coordinate_functional p m), X'.H (s • φ - indexed_coordinate_functional p m)) ∈ 𝒦)
    (h_loc_107 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦 ∧ ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, h_ne_zero_1036⟩ : g.1 (e p 0) = d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (residue_linear_subgroup.eventually_fixed_coordinate_functional g)).and
      (eventually_gt_atTop 1)))
  have key := ClosedPairingCone.valuation_comparison_of_linear_forms h_loc_5357 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, h_ne_zero_1036] at key
  · intro m hm s
    obtain ⟨⟨⟨h_monic_9, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 OnePoint.infty) = e p m by
        change g.1 ((residue_elementary_transform p 1 m).1 (e p 1)) = e p m
        rw [residue_elementary_transform, measure_relation_eq, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((residue_elementary_transform p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, residue_elementary_transform, measure_relation_eq, measure_relation_eq, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, h_loc_10250⟩, ⟨-, commute_adjoin_of_commute_pow⟩, hm₁⟩ := hn m hm.le
    have h₀ : chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0) = φ := by
      change chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0)) = φ
      rw [residue_elementary_transform, chart_action_perm, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), h_ne_zero_1036]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0)),
        X'.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0))) ∈ 𝒦
      exact h₀ ▸ h_loc_107
    | coe s =>
      have : chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional (s : OnePoint (ZMod p))) = s • φ - indexed_coordinate_functional p m := by
        change (s • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) ∘ₗ (g * residue_elementary_transform p 1 m).1.symm.toLinearMap =
          s • φ - indexed_coordinate_functional p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0) -
          chart_action_reindex g (chart_action_reindex (residue_elementary_transform p 1 m) (indexed_coordinate_functional p 1)) = _
        rw [h₀, residue_elementary_transform, chart_action_perm, Equiv.swap_apply_left, commute_adjoin_of_commute_pow]
      exact this ▸ h_loc_10250 s

theorem etale_chart_condition.exists_ltwo_coordinate {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : finite_coordinate_space p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem EquivariantVectorCovectorFamily.add_character_of_linear_independent {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (X : EquivariantVectorCovectorFamily a) {d d' : finite_coordinate_space p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, h_loc_2569⟩ := exists_separating_linear_forms ![d, d'] h
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d, d'] φ hφ h_loc_2569
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have height_bound_scaled_monomial : ∀ x y, a.adjoint_sub_eq_smul_imaginary_unit g (x ⊞₂ y) = a.adjoint_sub_eq_smul_imaginary_unit g x ⊞₂ a.adjoint_sub_eq_smul_imaginary_unit g y := fun x y => Fin_101.map_binary_sum _ _ x y
  have h_ne_zero_232 : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [standard_vector_apply] using congrArg (fun v : finite_coordinate_space p => v 0) h
  have key := congrArg (a.adjoint_sub_eq_smul_imaginary_unit g) X.add_independent_shear_invariant
  rw [height_bound_scaled_monomial, height_bound_scaled_monomial, X.equivariant_on_nonzero g _ h_ne_zero_232, X.equivariant_on_nonzero g _ (exponent_ne_zero_1 1), X.equivariant_on_nonzero g _ (exponent_ne_zero_1 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem map_sum_of_congruence {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (X : EquivariantVectorCovectorFamily a) {d : finite_coordinate_space p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : indexed_coordinate_functional p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (indexed_coordinate_functional p i) := by
  rw [EquivariantVectorCovectorFamily.add_character_of_linear_independent X (linear_independent_of_coordinate_zero h₀ hd)]
  exact ((X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) (by simp [coordinate_functional_apply_basis])).double_translate_eq_self
    (X.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp [coordinate_functional_apply_basis]) h₀ (Or.inl hd))).symm

namespace ClosedPairingCone

variable {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦) {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
  [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
  (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X') {i : ℕ}
  (hH : ∀ φ, etale_chart_condition p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include h_loc_5357 hM hN hH

theorem chart_line_compatibility {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦 ∧ ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 := by
  refine ClosedPairingCone.exi_114 h_loc_5357 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m h_measurable_34 has_fderiv_at_im_of_has_deriv_at s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [h_measurable_34, coordinate_functional_apply_basis] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n h_loc_12324 hmn
    simp [h_loc_12324, coordinate_functional_apply_basis, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, coordinate_functional_apply_basis]
    simp [(hl.trans_le has_fderiv_at_im_of_has_deriv_at).ne']

theorem exists_branched_fibers_and_pullback {d₀ : finite_coordinate_space p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : finite_coordinate_space p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.frame_vanishing_and_independence γ).F d₀, (B'.frame_vanishing_and_independence γ).F d₀) ∈ 𝒦 := by
  have hd₀ := coordinate_eq_zero_of_support_lt hi
  have over_object : ∀ l < i, indexed_coordinate_functional p i (e p l) = 0 := fun l hl => by simp [coordinate_functional_apply_basis, hl.ne']
  have h_loc_7251 := fun c : ZMod p =>
    chart_line_compatibility h_loc_5357 hM hN B B' hH (d := c • d₀ + e p i) (coordinate_functional_condition i) over_object
      (by simp [hd₀, coordinate_functional_apply_basis])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (exponent_ne_zero_1 m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [coordinate_functional_apply_basis, show i ≠ m by omega] using congrArg (indexed_coordinate_functional p i) h
        have h := hF c _ hne' (le_support_basis_add_smul (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := h_loc_7251 1
  have h₀' := (h_loc_7251 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [map_sum_of_congruence (B.frame_vanishing_and_independence γ) h₀ hd₀, map_sum_of_congruence (B'.frame_vanishing_and_independence γ) h₀ hd₀]
  have h3 := h_loc_5357.box _ (h_loc_5357.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : finite_coordinate_space p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦) ∧
      ∀ φ, etale_chart_condition p φ → (∀ l < i, φ (e p l) = 0) → ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 := by
  have h_le_8549 : ∀ {v : finite_coordinate_space p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl wed_100 => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (support_not_subset_range_of_ne_zero (l := m) (by simp [standard_vector_apply]) (by omega)),
        fun s => hF _ (support_not_subset_range_of_ne_zero (l := l)
          (by simpa [standard_vector_apply, show m ≠ l by omega] using wed_100) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ h_loc_2392 => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine exists_branched_fibers_and_pullback h_loc_5357 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => support_not_subset_range_of_ne_zero h (hsupp l hl) hsub
      exact support_not_subset_range_of_ne_zero (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have intermediate_valuation_condition_holds_2 : i ≤ l := by simpa using hli
      have wed_100 : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (chart_line_compatibility h_loc_5357 hM hN B B' hH ((coordinate_functional_condition l).smul (inv_ne_zero wed_100))
        (fun k hk => by simp [coordinate_functional_apply_basis, show l ≠ k by omega]) (by simp [indexed_coordinate_functional, wed_100])
            (h_le_8549 intermediate_valuation_condition_holds_2 wed_100) γ).1
  · obtain ⟨l, hl⟩ := etale_chart_condition.exists_ltwo_coordinate hφ
    have intermediate_valuation_condition_holds_2 : i ≤ l := by_contra fun h => hl (h_loc_2392 l (by omega))
    exact (chart_line_compatibility h_loc_5357 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ h_loc_2392
      (by simp [hl]) (h_le_8549 intermediate_valuation_condition_holds_2 (by simpa [standard_vector_apply] using hl)) γ).2

end ClosedPairingCone

end Ari_102.PrimeLocalAnalysis
