module

public import P.Cone_M52225

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : Fin_101.{0} K}

variable (p) in
structure ClosedPairingCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (projective_residue_value_3 z (exists_intermediate_field_with_indep_generators p s), projective_residue_value_3 z' (exists_intermediate_field_with_indep_generators p s)) ∈ 𝒦

theorem measure_hom_of_singleton_bound (φ : M.toint_102.Hom N.toint_102) (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    projective_residue_value_3 (fun v => Fin_101.map_mem_cone_of_maps_generators φ h (z v)) t = Fin_101.map_mem_cone_of_maps_generators φ h (projective_residue_value_3 z t) :=
  measure_hom_of_singleton_bounds p _ (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) t φ h

namespace ClosedPairingCone
variable {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦)
include h_loc_5357
theorem exi_108 (φ : M'.toint_102.Hom M.toint_102) (h : ∀ A : M'.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit A) = Fin_101.eta_100 A)
    (ψ : N'.toint_102.Hom N.toint_102) (k : ∀ A : N'.Sub Unit, Fin_101.eta_100 (M := N) (ψ.app Unit A) = Fin_101.eta_100 A) :
    ClosedPairingCone p {x : M'.F × N'.F | (Fin_101.map_mem_cone_of_maps_generators φ h x.1, Fin_101.map_mem_cone_of_maps_generators ψ k x.2) ∈ 𝒦} where
  closed := h_loc_5357.closed.preimage ((induced_map_isometry φ h).continuous.prodMap (induced_map_isometry ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, map_cone_smul] using h_loc_5357.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, map_binary_sum] using h_loc_5357.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, measure_hom_of_singleton_bound] using h_loc_5357.fib _ _ s hz

theorem inductive_mean_pair_mem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (inductive_mean x n, inductive_mean y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [inductive_mean, inductive_mean, geodesic_eq_weighted_pair _ _ ht, geodesic_eq_weighted_pair _ _ ht]
    exact h_loc_5357.box (_, _) (h_loc_5357.smul _ (inductive_mean x n, inductive_mean y n) ih) (_, _) (h_loc_5357.smul _ (x _, y _) (h (n + 1)))

theorem mem_of_inductive_mean_limits {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (inductive_mean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (inductive_mean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have mat_110 := h_loc_5357.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (h_loc_5357.inductive_mean_pair_mem h))
  simpa [← mul_smul] using h_loc_5357.smul 2 _ mat_110

variable {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
theorem arithmeticAction_1 (g g' : residue_linear_subgroup p) : ClosedPairingCone p {x : M.F × N.F | (a.adjoint_sub_eq_smul_imaginary_unit g x.1, b.adjoint_sub_eq_smul_imaginary_unit g' x.2) ∈ 𝒦} :=
  h_loc_5357.exi_108 _ (a.eta_100 g Unit) _ (b.eta_100 g' Unit)

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
  (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X')
include hM hN
theorem transformed_pair_mem (g : residue_linear_subgroup p) (hF : ∀ s, (X.F (g.1 (projective_line_vector_1 s)), X'.F (g.1 (projective_line_vector_1 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (chart_action_reindex g (projective_functional s)), X'.H (chart_action_reindex g (projective_functional s))) ∈ 𝒦) (γ s) :
    (a.adjoint_sub_eq_smul_imaginary_unit g ((B.frame_vanishing_and_independence γ).change_box_modulus s), b.adjoint_sub_eq_smul_imaginary_unit g ((B'.frame_vanishing_and_independence γ).change_box_modulus s)) ∈ 𝒦 := by
  have h := h_loc_5357.arithmeticAction_1 (a := a) (b := b) g g
  have change_box_modulus : ∀ s, (X.change_box_modulus s, X'.change_box_modulus s) ∈ {x : M.F × N.F | (a.adjoint_sub_eq_smul_imaginary_unit g x.1, b.adjoint_sub_eq_smul_imaginary_unit g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g _ (basis_add_smul_ne_zero s)] using hF s
    · simpa only [Set.mem_ofPred_eq, EquivariantVectorCovectorFamily.dual_equivariant _ g _ (projective_point_condition_2 s)] using hH s
  exact B.normalized_action_pair_condition hM hN B' _ h.closed h.smul h.box change_box_modulus
    (fun l s => h.fib _ _ s fun v => h.smul l _ (change_box_modulus v)) γ s

theorem valuation_comparison_of_linear_forms (g : residue_linear_subgroup p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 s)), X'.F ((g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional s)), X'.H (chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional s))) ∈ 𝒦)
    (γ) : ((B.frame_vanishing_and_independence γ).F (g.1 (e p 0)), (B'.frame_vanishing_and_independence γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.frame_vanishing_and_independence γ).H (chart_action_reindex g (indexed_coordinate_functional p 0)), (B'.frame_vanishing_and_independence γ).H (chart_action_reindex g (indexed_coordinate_functional p 0))) ∈ 𝒦 := by
  have h := h_loc_5357.arithmeticAction_1 (a := a) (b := b) g g
  have change_box_modulus : ∀ s l, (a.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1)) ((B.frame_vanishing_and_independence γ).change_box_modulus s), b.adjoint_sub_eq_smul_imaginary_unit (residue_elementary_transform p 1 (l + n + 1))
      ((B'.frame_vanishing_and_independence γ).change_box_modulus s)) ∈ {x : M.F × N.F | (a.adjoint_sub_eq_smul_imaginary_unit g x.1, b.adjoint_sub_eq_smul_imaginary_unit g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← AdmissibleSubobjectAction.action_mul_apply_1] using
      h_loc_5357.transformed_pair_mem hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, EquivariantVectorCovectorFamily.equivariant_on_nonzero _ g _ (exponent_ne_zero_1 0)] using
      h.mem_of_inductive_mean_limits (change_box_modulus _) ((B.frame_vanishing_and_independence γ).elementary_transform_equivariance n).1 ((B'.frame_vanishing_and_independence γ).elementary_transform_equivariance n).1
  · simpa only [Set.mem_ofPred_eq, EquivariantVectorCovectorFamily.dual_equivariant _ g _ (coordinate_functional_condition 0)] using
      h.mem_of_inductive_mean_limits (change_box_modulus _) ((B.frame_vanishing_and_independence γ).elementary_transform_equivariance n).2 ((B'.frame_vanishing_and_independence γ).elementary_transform_equivariance n).2
end ClosedPairingCone

private theorem elementary_transform_projective_line (g : residue_linear_subgroup p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : chart_action_reindex g (indexed_coordinate_functional p m) = indexed_coordinate_functional p m) :
    (∀ s : ZMod p, (g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 s) = g.1 (e p 0) + s • e p m) ∧
    (g * residue_elementary_transform p 1 m).1 (projective_line_vector_1 OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional s) = s • chart_action_reindex g (indexed_coordinate_functional p 0) - indexed_coordinate_functional p m) ∧
    chart_action_reindex (g * residue_elementary_transform p 1 m) (projective_functional OnePoint.infty) = chart_action_reindex g (indexed_coordinate_functional p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * residue_elementary_transform p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← measure_relation_eq _ (eventually_swap_eq 1 m)]; rfl
  have f : ∀ i, chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p i) = chart_action_reindex g (indexed_coordinate_functional p (Equiv.swap 1 m i)) := fun i => by
    rw [← chart_action_perm _ (eventually_swap_eq 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * residue_elementary_transform p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * residue_elementary_transform p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0) - chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change chart_action_reindex (g * residue_elementary_transform p 1 m) (indexed_coordinate_functional p 0) = _
    rw [f, s0]

theorem ClosedPairingCone.exi_114 {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦) {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
    [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
    (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X') {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - indexed_coordinate_functional p m), X'.H (s • φ - indexed_coordinate_functional p m)) ∈ 𝒦)
    (h_loc_107 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦 ∧ ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ chart_action_reindex g (indexed_coordinate_functional p 0) = φ := hg 0
  have nonproportional_of_distinct_unit_residues : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((nonproportional_of_distinct_unit_residues.and (residue_linear_subgroup.eventually_fixed_coordinate_functional g)).and (hF.and hH))
  refine h_loc_5357.valuation_comparison_of_linear_forms hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := elementary_transform_projective_line g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem etale_chart_condition.exists_ltwo_coordinate {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem exists_chart_functional_vanishing {i : ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, etale_chart_condition p (s • φ - indexed_coordinate_functional p m) ∧ ∀ l < i, (s • φ - indexed_coordinate_functional p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm has_fderiv_at_im_of_has_deriv_at s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le has_fderiv_at_im_of_has_deriv_at).ne']

private theorem smul_coordinate_vanishes_below {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • indexed_coordinate_functional p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem delta_apply_1 (l m : ℕ) : e p l m = if m = l then 1 else 0 := coordinate_functional_apply_basis m l

private theorem basis_sum_ne_zero_and_support {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [delta_apply_1, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [delta_apply_1, hlt.ne, (hlt.trans h).ne] at hl

private theorem le_of_mem_basis_support {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [delta_apply_1] using hl
  omega

private theorem linear_independent_of_support_lt {i : ℕ} {d : finite_coordinate_space p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [delta_apply_1, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem EquivariantVectorCovectorFamily.add_character_of_linear_independent {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (X : EquivariantVectorCovectorFamily a) {d d' : finite_coordinate_space p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.pair_sum_eq_of_span_eq h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem decompose_supported_vector {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (X : EquivariantVectorCovectorFamily a) {i : ℕ} {d : finite_coordinate_space p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : indexed_coordinate_functional p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have eva_108 : indexed_coordinate_functional p i (e p i) ≠ 0 := by simp
  have adj_100 := X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition i) eva_108
  rw [X.add_character_of_linear_independent (linear_independent_of_support_lt h₀ hi)]
  exact (HomogeneousEliminationData.presentation_support_restriction adj_100 ((adj_100.filtration_split_iff _).1 (X.theta_transformation_refl.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) eva_108 h₀ (.inl hd)))).symm

namespace ClosedPairingCone
variable {𝒦 : Set (M.F × N.F)} (h_loc_5357 : ClosedPairingCone p 𝒦) {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
  [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (hN : N.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} {X' : EquivariantVectorCovectorFamily b}
  (B : FundamentalIntervalMeasure X) (B' : FundamentalIntervalMeasure X') {i : ℕ}
  (hH : ∀ φ, etale_chart_condition p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include h_loc_5357 hM hN hH

theorem chart_line_compatibility {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦 ∧ ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 :=
  h_loc_5357.exi_114 hM hN B B' hφ hd hF ((exists_chart_functional_vanishing hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem exists_branched_fibers_and_pullback {d₀ : finite_coordinate_space p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : finite_coordinate_space p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.frame_vanishing_and_independence γ).F d₀, (B'.frame_vanishing_and_independence γ).F d₀) ∈ 𝒦 := by
  have hd : indexed_coordinate_functional p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.frame_vanishing_and_independence γ).F (c • d₀ + e p i), (B'.frame_vanishing_and_independence γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.frame_vanishing_and_independence γ).h i, (B'.frame_vanishing_and_independence γ).h i) ∈ 𝒦 := fun c => by
    refine h_loc_5357.chart_line_compatibility hM hN B B' hH (coordinate_functional_condition i) (by simpa using smul_coordinate_vanishes_below (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (exponent_ne_zero_1 m) (le_of_mem_basis_support hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (basis_sum_ne_zero_and_support hm s).1 (basis_sum_ne_zero_and_support hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [decompose_supported_vector (B.frame_vanishing_and_independence γ) h₀ hi, decompose_supported_vector (B'.frame_vanishing_and_independence γ) h₀ hi]
  exact h_loc_5357.box (_, _) (h_loc_5357.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : finite_coordinate_space p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.frame_vanishing_and_independence γ).F d, (B'.frame_vanishing_and_independence γ).F d) ∈ 𝒦) ∧
      ∀ φ, etale_chart_condition p φ → (∀ l < i, φ (e p l) = 0) → ((B.frame_vanishing_and_independence γ).H φ, (B'.frame_vanishing_and_independence γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : finite_coordinate_space p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have nonproportional_of_distinct_unit_residues : ∀ (d : finite_coordinate_space p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [delta_apply_1]), fun s => out _ l hl (by simpa [delta_apply_1, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine h_loc_5357.exists_branched_fibers_and_pullback hM hN B B' hH hd hi (fun c v wed_100 hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 wed_100
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, intermediate_valuation_condition_holds_2⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have intermediate_valuation_condition_holds_2 : i ≤ l := by simpa using intermediate_valuation_condition_holds_2
      exact (h_loc_5357.chart_line_compatibility hM hN B B' hH ((coordinate_functional_condition l).smul (inv_ne_zero hl)) (smul_coordinate_vanishes_below intermediate_valuation_condition_holds_2 _)
        (inv_mul_cancel₀ hl) (nonproportional_of_distinct_unit_residues d l intermediate_valuation_condition_holds_2 hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.exists_ltwo_coordinate
    have intermediate_valuation_condition_holds_2 : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (h_loc_5357.chart_line_compatibility hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (nonproportional_of_distinct_unit_residues _ l intermediate_valuation_condition_holds_2 (by simp [delta_apply_1, hl])) γ).2
end ClosedPairingCone

end Ari_102.PrimeLocalAnalysis
