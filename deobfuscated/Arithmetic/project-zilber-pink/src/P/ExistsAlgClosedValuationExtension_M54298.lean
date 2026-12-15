module
public import P.IsUnitCastPrimePower_M78630
public import P.PositiveDepthLatticeBound_M68143

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

variable {X : determinant_product_equations} {R : UltrafilterScale} {δ : ℝ} {a b c : ℕ → ℕ}

section IntegralMatrixHypotheses
variable {τ : Fin 7 → ℝ≥0} (W : RankedValueSpace X R τ) (s : RationalUltrascale)
private theorem RankedValueSpace.eval_atom (x : SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [RankedValueSpace.ev, BoundedLatticePairs.bind_atom]
private theorem RankedValueSpace.evaluation_sup (x y : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [RankedValueSpace.ev, BoundedLatticePairs.bind_bihomogeneous_sup, BoundedLatticePairs.eval_sup]

private theorem RankedValueSpace.aeval_map_subtype_rename (x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : prime_measure_index_1))) := by
  simp [RankedValueSpace.ev, up, BoundedLatticePairs.eval_bind_2, BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.bind_atom]; rfl
private theorem RankedValueSpace.eval_lift_inf (x y : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [RankedValueSpace.aeval_map_subtype_rename, BoundedLatticePairs.eval_inf]
private theorem RankedValueSpace.eval_lift_sup (x y : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [RankedValueSpace.aeval_map_subtype_rename, BoundedLatticePairs.eval_sup]
private theorem up_constant_atom (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up prime_measure_index_1 (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem lift_singleton_atom (γ : ℝ) : up prime_measure_index_1 (subgroup_set_condition.o γ) = .atom (.t 0 {6} γ) := by
  show BoundedLatticePairs.atom (SevenIndexConstraint.t (fun l => ((0 : WittCoordinateLift ℤ) l : prime_measure_index_1)) {6} γ) = _
  congr

private theorem RankedValueSpace.eval_fold_sup_bounds (x₀ : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) (l : List (BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.fold_lattice_pairs x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.fold_lattice_pairs x₀ l)) := by
  simp only [RankedValueSpace.aeval_map_subtype_rename]; exact (BoundedLatticePairs.fold_eval_le_iff _).1 le_rfl

private theorem RankedValueSpace.eval_relation_le_weight (t : FilteredNilpotentGenerators R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [RationalUltrascale.M]
  refine W.corner t _ fun β => (((BoundedLatticePairs.le_combined_eval_iff W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, BoundedLatticePairs.eval_atom_1]; exact inf_le_right

private def FunctionFieldFrameBounds {n : ℕ} (x : WeightedResidueData (WittCoordinateLift prime_measure_index_1) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.AlgebraicCoordinateData
private theorem box_inf_iff {α : Type} (q : α → Prop) (x y : BoundedLatticePairs α) : (x ⊓ y).box_parametrization_principle q ↔ x.box_parametrization_principle q ∧ y.box_parametrization_principle q := Iff.rfl
private theorem frame_bounds_compact_chart {n : ℕ} (β : FilteredNilpotentGenerators n) (α : ℝ) : FunctionFieldFrameBounds (RationalUltrascale.compact_chart_density_gluing n β α : WeightedResidueData (WittCoordinateLift prime_measure_index_1) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [RationalUltrascale.compact_chart_density_gluing] using congrFun h β⟩
private theorem periodic_relation_of_coefficients {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : FilteredNilpotentGenerators n, β.matrix_evaluations_eq_on_domain = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem weighted_residue_specialization {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    FunctionFieldFrameBounds (s.mat_100 n ω γ : WeightedResidueData (WittCoordinateLift prime_measure_index_1) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := periodic_relation_of_coefficients hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [RationalUltrascale.mat_100] using congrFun h β)⟩
private theorem box_parametrization_of_filtered_generators (n : ℕ) : (s.M n : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift prime_measure_index_1) n)).box_parametrization_principle FunctionFieldFrameBounds := by
  simp only [RationalUltrascale.M, BoundedLatticePairs.box_parametrization_cons_iff, BoundedLatticePairs.atom_satisfies_iff, List.mem_map, Finset.mem_toList]
  refine ⟨frame_bounds_compact_chart _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨frame_bounds_compact_chart _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem box_parametrization_of_witt_lift {n : ℕ} (hn : 0 < n) : (s.Pol_101 n : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift prime_measure_index_1) n)).box_parametrization_principle FunctionFieldFrameBounds := by
  refine (box_inf_iff _ _ _).2 ⟨box_parametrization_of_filtered_generators s n, ?_⟩
  simp only [BoundedLatticePairs.box_principle_fold, BoundedLatticePairs.atom_satisfies_iff, List.mem_map, Finset.mem_toList]
  exact ⟨weighted_residue_specialization s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact frame_bounds_compact_chart _ _⟩

private theorem RankedValueSpace.eval_mem_tight_box {z} (hz : SmallRangeSequence R τ z) {x : BoundedLatticePairs (WeightedResidueData (WittCoordinateLift prime_measure_index_1) R.n)} (hx : x.box_parametrization_principle FunctionFieldFrameBounds) :
    x.eval W.val ∈ W.Tight z := by
  refine BoundedLatticePairs.box_parametrization_principle.eval_mem_of_sup_inf_closed W.val (W.tight_sup_closed z hz) (W.inf_mem_tight z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.val_mem_of_small_range ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem RankedValueSpace.approximation_mem_tight (hn : 0 < R.n) {z} (hz : SmallRangeSequence R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.mab_100 R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := periodic_relation_of_coefficients hn l
  exact W.val_mem_of_small_range (s.mab_100 R.n z T θ) hz (.inl fun h => by simpa [RationalUltrascale.mab_100, hβ, hl] using congrFun h β)
private theorem bounded_adjoint_lattice_zero (hτ : ∀ l, 0 < τ l) : SmallRangeSequence R τ 0 := by
  convert small_range_of_coordinate_lift R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g)
include hu hg

private theorem RankedValueSpace.reindex_sigma_nonpos_1 {S S' : W.𝔏} (h : S ≤ S') : W.reindex_sigma_of_admissible u g S S' ≤ 0 :=
  (W.reindexed_sum_le_depth_mul_rel u g S S' hu hg).trans (by rw [Con_101.ree_100 h, mul_zero])

end IntegralMatrixHypotheses

section
variable {τ : Fin 7 → ℝ≥0} (W : RankedValueSpace X R τ) (s : RationalUltrascale) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem RankedValueSpace.eval_atom_mem_tight {z} (hz : SmallRangeSequence R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.eval_atom]; simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1]
  exact W.tight_sup_closed z hz _ (W.inf_mem_tight z hz _ (W.eval_mem_tight_box hz (box_parametrization_of_filtered_generators s _)) _ (W.approximation_mem_tight s hn hz hT θ)) _
    (W.eval_mem_tight_box hz (box_parametrization_of_witt_lift s hn))

set_option linter.unusedSectionVars false in
theorem RankedValueSpace.invariant_subspace_of_real_part {z} (hz : SmallRangeSequence R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.eval_atom]; simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1]
  exact W.tight_sup_closed z hz _ (W.inf_mem_tight z hz _ (W.eval_mem_tight_box hz (box_parametrization_of_filtered_generators s _)) _
    (W.eval_mem_tight_box (x := .atom _) hz (weighted_residue_specialization s hn hω γ))) _ (W.eval_mem_tight_box hz (box_parametrization_of_witt_lift s hn))

theorem RankedValueSpace.evaluation_up_mem_tight {x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))} (hx : x.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : SmallRangeSequence R τ 0 := bounded_adjoint_lattice_zero hτ
  rw [W.aeval_map_subtype_rename]
  refine BoundedLatticePairs.box_parametrization_principle.eval_mem_of_sup_inf_closed _ (W.tight_sup_closed 0 h0) (W.inf_mem_tight 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.eval_atom_mem_tight s hτ hn (small_range_of_coordinate_lift R hτ y) h.1 θ
    rwa [W.map_int_lift_eq_zero_value] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.invariant_subspace_of_real_part s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem RankedValueSpace.affine_relation_depth_bound {u g z} (θ : ℝ) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : SmallRangeSequence R τ z) (e : z 6 = algebraic_relation_of_cofinite_specializations u) :
    W.reindex_sigma_of_admissible u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (subgroup_set_condition.o (g + θ)))) ≤ 0 := by
  have h0 : SmallRangeSequence R τ 0 := bounded_adjoint_lattice_zero hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.period_index_pos.le
  have eval_zero_combination_eq_sq : (s.mab_100 R.n (0 : WittCoordinateLift prime_measure_index_1) {6} (g + θ)) =
      ⟨0, (s.mab_100 R.n z {6} θ).s, 0, (s.mab_100 R.n z {6} θ).β - g * s.N⟩ := by
    simp only [RationalUltrascale.mab_100, WeightedResidueData.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.mab_100 R.n z {6} θ).s (s.mab_100 R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [RationalUltrascale.mab_100])
  rw [← eval_zero_combination_eq_sq] at hcon
  rw [lift_singleton_atom, W.eval_atom, W.eval_atom]; simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1]
  set M := (s.M R.n).eval W.val
  set O := (s.Pol_101 R.n).eval W.val
  set A := W.val (s.mab_100 R.n z {6} θ)
  set B := W.val (s.mab_100 R.n (0 : WittCoordinateLift prime_measure_index_1) {6} (g + θ))
  have matrix_family_bounded_sum : ∀ z, SmallRangeSequence R τ z → M ∈ W.Tight z := fun z hz => W.eval_mem_tight_box hz (box_parametrization_of_filtered_generators s _)
  have is_term_binary_apply : A ∈ W.Tight z := W.approximation_mem_tight s hn hz (Finset.singleton_nonempty 6) θ
  have span_pow_le_derivation_filtration : B ∈ W.Tight 0 := W.approximation_mem_tight s hn h0 (Finset.singleton_nonempty 6) _
  have shifted_commutator_sandwich_eq_zero := W.sup_le_add u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.inf_mem_tight z hz _ (matrix_family_bounded_sum z hz) _ is_term_binary_apply) _ (W.eval_mem_tight_box hz (box_parametrization_of_witt_lift s hn))
  have mul_106 := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := W.reindexed_sum_triangle u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have scaled_product_le_scaled_sq := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have connected_invariant_open_comparison := W.inf_le_add u _ 0 (M ⊓ A) hu hg' h0 _ (matrix_family_bounded_sum 0 h0) _ span_pow_le_derivation_filtration
  have card_orthogonal_set_le := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' (inf_le_left : M ⊓ A ≤ M)
  have differential_generating_system_seven := W.reindexed_sum_triangle u _ (M ⊓ A) A B hu hg'
  have differential_generating_system_2 := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' (inf_le_right : M ⊓ A ≤ A)
  have h_le_4739 : W.reindex_sigma_of_admissible u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem RankedValueSpace.eval_le_ultrascale_bound (x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.Pol_101 R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.eval_atom]
    cases a <;> simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.evaluation_sup s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [RankedValueSpace.ev, BoundedLatticePairs.homogeneous_action_inf, BoundedLatticePairs.eval_inf]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem RankedValueSpace.exists_alg_closed_valuation_extension {u g z} (θ : ℝ) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R)
    (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : SmallRangeSequence R τ z) (e : z 6 = algebraic_relation_of_cofinite_specializations u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (residue_parameter_endomorphism : S' ∈ W.Tight z) (packing_polynomial_bound : H ∈ W.Tight z) (eval_annihilator_eq_zero_iff : P ∈ W.Tight 0) (h₁ : Con_101.rel S (S' ⊔ H) ≤ r)
    (h₂ : Con_101.rel S' P ≤ ρ) (h₃ : Con_101.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (siegel_uniformization_of_galois_compatibility : H ≤ K)
    (ArithmeticAnalyticParametrization : P ⊓ W.ev s (up _ (subgroup_set_condition.o (g + θ))) ≤ K) :
    W.reindex_sigma_of_admissible u (g * s.N) S K ≤ (PadicComplexValuation.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : SmallRangeSequence R τ 0 := bounded_adjoint_lattice_zero hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.period_index_pos.le
  have has_matrix_derivative_at_ratio : 0 ≤ (PadicComplexValuation.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (subgroup_set_condition.o (g + θ)))
  have h_mem_716 : O ∈ W.Tight 0 := by
    simp only [O, lift_singleton_atom]; exact W.eval_atom_mem_tight s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, Con_101.rel X Y ≤ t → W.reindex_sigma_of_admissible u (g * s.N) X Y ≤ (PadicComplexValuation.fin u).depth R * (g * s.N) * t :=
    fun h => (W.reindexed_sum_le_depth_mul_rel u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h has_matrix_derivative_at_ratio)
  have shifted_commutator_sandwich_eq_zero := W.reindexed_sum_triangle u _ S (S' ⊔ H) K hu hg'
  have mul_106 := W.sup_le_add u _ z K hu hg' hz _ residue_parameter_endomorphism _ packing_polynomial_bound
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' siegel_uniformization_of_galois_compatibility
  have scaled_product_le_scaled_sq := W.reindexed_sum_triangle u _ S' (P ⊓ O) K hu hg'
  have connected_invariant_open_comparison := RankedValueSpace.reindex_sigma_nonpos_1 hu hg' ArithmeticAnalyticParametrization
  have card_orthogonal_set_le := W.inf_le_add u _ 0 S' hu hg' h0 _ eval_annihilator_eq_zero_iff _ h_mem_716
  have differential_generating_system_seven := W.reindexed_sum_triangle u _ S' T O hu hg'
  have differential_generating_system_2 := W.affine_relation_depth_bound s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem RankedValueSpace.disjoint_valuation_span_bound {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1))} (hu : ∀ f, (PadicComplexValuation.fin (u f)).AffineRelationSystem R ∧ 0 ≤ g f)
    (disjoint_span_image_1 : Pairwise fun f f' => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f'))) (hz : SmallRangeSequence R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (nonzero_separator_spec : ω ≠ 0) (h_ne_zero_397 : 0 ≤ γ) (hγ : γ < ∑ f, (PadicComplexValuation.fin (u f)).depth R * g f)
    (exists_nonarchimedean_product_approximation : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (exists_finsupp_finite_place_exponents : ∀ f, W.reindex_sigma_of_admissible (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (PadicComplexValuation.fin (u f)).depth R * (g f * s.N) * ρ) :
    Con_101.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f) / (∑ f, (PadicComplexValuation.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (PadicComplexValuation.fin (u f)).depth R * g f
  have hN := s.period_index_pos
  have h_loc_11894 : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.matrix_evaluations_eq_on_domain, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.eval_atom]; simp only [RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.eval_le_ultrascale_bound s x) (W.eval_le_ultrascale_bound s y)))
  have key := W.pairwise_independent_family_bound u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) disjoint_span_image_1 hz hω nonzero_separator_spec (mul_nonneg h_ne_zero_397 hN.le) exists_nonarchimedean_product_approximation ty
    ((W.eval_le_ultrascale_bound s x).trans (W.eval_relation_le_weight s _)) h_loc_11894
  have hsum : ∑ f, (PadicComplexValuation.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have height_linear_forms_le : ∑ f, W.reindex_sigma_of_admissible (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (PadicComplexValuation.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => exists_finsupp_finite_place_exponents f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans height_linear_forms_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section CMFieldProperties_1
variable {k : subgroup_set_condition} (hk : k.WeightParameterBounds)
include hk
omit hk in
private theorem valuation_extensions_nonempty : tendsto_of_flat_valuation_transfer.Nonempty := ⟨0, by simp [tendsto_of_flat_valuation_transfer]⟩
omit hk in
private theorem atom_satisfies_affine_relations {z : WittCoordinateLift ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (BoundedLatticePairs.atom (SevenIndexConstraint.t z T θ)).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := ⟨hT, h⟩
private theorem affine_constraint_auxiliary_relation : (k.h (V := WittCoordinateLift ℤ)).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem :=
  ⟨fun l => by fin_cases l <;> simp [subgroup_set_condition.weyl_element_anticommutes_cartan], ⟨4, by norm_num [subgroup_set_condition.weyl_element_anticommutes_cartan]⟩, hk.θ.le⟩
private theorem affine_system_parametrizes_powers (v : Fin 3) (e : ℕ) : (k.a v e).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  simp only [subgroup_set_condition.a, BoundedLatticePairs.box_principle_fold, List.mem_map]
  refine ⟨atom_satisfies_affine_relations valuation_extensions_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact atom_satisfies_affine_relations valuation_extensions_nonempty (by linarith [hk.θ])
private theorem affine_system_parametrizes_directions (v : Fin 3) : (k.d v).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  simp only [subgroup_set_condition.d, BoundedLatticePairs.box_principle_fold, List.mem_map]
  refine ⟨atom_satisfies_affine_relations Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact atom_satisfies_affine_relations Finset.univ_nonempty (by linarith [hk.θ])
private theorem affine_relation_box_parametrization : k.k₁.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  simp only [subgroup_set_condition.k₁, BoundedLatticePairs.box_principle_fold, List.mem_map, Finset.mem_toList]
  refine ⟨⟨affine_constraint_auxiliary_relation hk, fun l => by fin_cases l <;> simp [subgroup_set_condition.w₁, hk.residue_mass.2, hk.theta_sign_exponent.2], ⟨1, by simpa [subgroup_set_condition.w₁] using hk.theta_sign_exponent.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨affine_system_parametrizes_powers hk _ _, atom_satisfies_affine_relations (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem box_parametrization_of_affine_relations : k.k₂.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  simp only [subgroup_set_condition.k₂, BoundedLatticePairs.box_principle_fold, List.mem_map]
  refine ⟨⟨affine_constraint_auxiliary_relation hk, fun l => by fin_cases l <;> simp [subgroup_set_condition.w₂, hk.residue_mass.2, hk.theta_sign_exponent.2], ⟨1, by simpa [subgroup_set_condition.w₂] using hk.theta_sign_exponent.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨affine_relation_box_parametrization hk, affine_system_parametrizes_directions hk v⟩, atom_satisfies_affine_relations (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem tau_pos (l : Fin 7) : 0 < k.τ l := by
  have := hk.residue_mass.1; have := hk.theta_sign_exponent.1
  fin_cases l <;> simp [subgroup_set_condition.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem tau_six_eq_three_halves : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [subgroup_set_condition.τ]
omit hk in
private theorem weyl_coefficient_ne_zero : subgroup_set_condition.weyl_element_anticommutes_cartan ≠ 0 := fun h => by simpa [subgroup_set_condition.weyl_element_anticommutes_cartan] using congrFun h 4
private theorem first_weight_ne_zero : k.w₁ ≠ 0 := fun h => by
  have := hk.theta_sign_exponent.1; have h1 := congrFun h 1; simp [subgroup_set_condition.w₁] at h1; simp [h1] at this
private theorem second_weight_ne_zero : k.w₂ ≠ 0 := fun h => by
  have := hk.theta_sign_exponent.1; have h1 := congrFun h 1; simp [subgroup_set_condition.w₂] at h1; simp [h1] at this

end CMFieldProperties_1

section fueter_polya_assertion
variable {τ : Fin 7 → ℝ≥0} (W : RankedValueSpace X R τ) (s : RationalUltrascale) (k : subgroup_set_condition)

private theorem RankedValueSpace.inf_evaluation_le : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (subgroup_set_condition.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.eval_fold_sup_bounds s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ subgroup_set_condition.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [RankedValueSpace.eval_lift_sup] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [RankedValueSpace.eval_lift_inf] at this

private theorem RankedValueSpace.eval_lift_level_le : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (subgroup_set_condition.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.eval_fold_sup_bounds s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ subgroup_set_condition.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [RankedValueSpace.eval_lift_sup] at h1; exact h1, fun v wed_100 => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, wed_100, rfl⟩)
  rwa [RankedValueSpace.eval_lift_inf] at this

end fueter_polya_assertion

private theorem ThreeColorScaleFamily.factor_pos_and_le (h : CoprimeTripleSequence R δ a b c) {r₀ : ℕ} (F : ThreeColorScaleFamily R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : CoprimeTripleSequence R δ a b c) {k : subgroup_set_condition} (hk : k.WeightParameterBounds) (ha : (PadicComplexValuation.fin a).depth R < k.residue_mass) (F : ThreeColorScaleFamily R k.r₀ a b c)
  (hn : 0 < R.n) (W : RankedValueSpace X R k.τ)
include h hk ha hn

theorem lattice_valuation_relation_of_depth_bound (hγ : k.γ₁ < ∑ f, (PadicComplexValuation.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : RationalUltrascale) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.encard_bounded_polynomial_pairs_le F, Con_101.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    Con_101.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := tau_pos hk
  obtain ⟨h₁, -, hf, -⟩ := small_range_mixed_monomial h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (PadicComplexValuation.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have exists_finsupp_finite_place_exponents : ∀ f, W.reindex_sigma_of_admissible (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (PadicComplexValuation.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.scale_family_coordinate_list F f, Con_101.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [subgroup_set_condition.encard_bounded_polynomial_pairs_le, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have h_linIndep_45 := (h.finite_valuation_depth_eq (ThreeColorScaleFamily.factor_pos_and_le h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [subgroup_set_condition.types, (F.he f).1, (F.he f).2, hg]
      refine W.exists_alg_closed_valuation_extension s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [tau_six_eq_three_halves]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)) tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.eval_atom_mem_tight s hτ hn (hf f) valuation_extensions_nonempty _) (W.invariant_subspace_of_real_part s hτ hn (hf f) weyl_coefficient_ne_zero _)
        (W.evaluation_up_mem_tight s hτ hn (affine_system_parametrizes_powers hk _ _)) ?_
        (hp (.atom (.t (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)) tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [subgroup_set_condition.scale_family_coordinate_list]))
        (hp (.atom (.t (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)) tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)),
          .atom (.t (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [subgroup_set_condition.scale_family_coordinate_list]))
        (le_sup_left.trans (W.inf_evaluation_le s k).1) ?_
      · simpa only [RankedValueSpace.evaluation_sup] using
          hp (k.S₁ a b, .atom (.t (valuation_subring_coordinate_criterion a b (F.u f) (F.u' f)) tendsto_of_flat_valuation_transfer (3 * k.θ + k.θ)) ⊔ k.h) (by simp [subgroup_set_condition.scale_family_coordinate_list])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.inf_evaluation_le s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.reindexed_sum_le_depth_mul_rel (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [subgroup_set_condition.w₁, subgroup_set_condition.τ, z₁]
  have := W.disjoint_valuation_span_bound s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.disjoint_span_image_1 h₁ hω (first_weight_ne_zero hk) hk.γ₁
    hD (W.eval_atom_mem_tight s hτ hn h₁ valuation_extensions_nonempty _) (W.evaluation_up_mem_tight s hτ hn (affine_relation_box_parametrization hk))
    (le_sup_right.trans (W.inf_evaluation_le s k).1) exists_finsupp_finite_place_exponents
  calc _ ≤ _ := this
    _ = _ := by ring

theorem evaluation_relation_of_linear_bound {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : RationalUltrascale) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.encard_bounded_polynomial_pairs_le F, Con_101.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    Con_101.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    Con_101.rel (W.ev s (k.valuation_specialization a b).1) (W.ev s (k.valuation_specialization a b).2) ≤ C' * r := by
  have hτ := tau_pos hk
  obtain ⟨-, h₂, -, wed_100⟩ := small_range_mixed_monomial h hk ha F
  obtain ⟨h_arg_2276, affine_relation_system_of_lt_prime, pulled_back_operator_condition, bounded_polynomial_projection, h_arg_1069⟩ := h.exists_finsupp_finite_place_exponents
  have h_loc_22239 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := h_loc_22239.1.trans h_loc_22239.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq bounded_field_representation_one => ?_⟩
  have infinite_place_two : ∀ v ∈ [(1 : Fin 3), 2], (PadicComplexValuation.fin (![a, b, c] v)).AffineRelationSystem R → (PadicComplexValuation.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.reindex_sigma_of_admissible (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (PadicComplexValuation.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.indexed_witt_list a b c v, Con_101.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [subgroup_set_condition.encard_bounded_polynomial_pairs_le, hq'])
    set tendsto_padic_of_pow_dvd_sub : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)) := .atom (.t (mixed_monomial_coordinate a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s tendsto_padic_of_pow_dvd_sub
    have hK₁ : Con_101.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have definable_formula_exists_arrays : Con_101.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (tendsto_padic_of_pow_dvd_sub, .atom (.t (z₁ a b) tendsto_of_flat_valuation_transfer (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [tendsto_padic_of_pow_dvd_sub, subgroup_set_condition.indexed_witt_list])
        rwa [RankedValueSpace.evaluation_sup, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : Con_101.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        Con_101.ree_100 (le_sup_left.trans (W.inf_evaluation_le s k).1)
      linarith [Con_101.rel_triangle_1 T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        Con_101.relation_join_bound (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.exists_alg_closed_valuation_extension s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [tau_six_eq_three_halves, hd]; norm_num) hg₂ (wed_100 v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.eval_atom_mem_tight s hτ hn (wed_100 v) Finset.univ_nonempty _) (W.invariant_subspace_of_real_part s hτ hn (wed_100 v) weyl_coefficient_ne_zero _)
      (W.evaluation_up_mem_tight s hτ hn ⟨affine_relation_box_parametrization hk, affine_system_parametrizes_directions hk v⟩) ?_ ?_
      (hp (tendsto_padic_of_pow_dvd_sub, .atom (.t (mixed_monomial_coordinate a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [tendsto_padic_of_pow_dvd_sub, subgroup_set_condition.indexed_witt_list]))
      (le_sup_left.trans (W.eval_lift_level_le s k).1) ?_
    · simpa only [RankedValueSpace.evaluation_sup] using hp (k.S₂ a b, tendsto_padic_of_pow_dvd_sub ⊔ k.h) (by simp [tendsto_padic_of_pow_dvd_sub, subgroup_set_condition.indexed_witt_list])
    · rw [RankedValueSpace.eval_lift_inf]
      linarith [Con_101.rel_inf_le_add_1 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (tendsto_padic_of_pow_dvd_sub, up _ (k.d v)) (by simp [tendsto_padic_of_pow_dvd_sub, subgroup_set_condition.indexed_witt_list])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.eval_lift_level_le s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (PadicComplexValuation.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, pulled_back_operator_condition, bounded_polynomial_projection]; ring
  have disjoint_span_image_1 : Pairwise fun f f' : Fin 2 => (PadicComplexValuation.fin (u f)).places_coprime R (.fin (u f')) := by
    have h_loc_24191 : (PadicComplexValuation.fin c).places_coprime R (.fin b) := by simp only [PadicComplexValuation.places_coprime] at h_arg_1069 ⊢; exact h_arg_1069.mono fun i h => h.symm
    intro f f' eva_108; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [subgroup_set_condition.w₂, subgroup_set_condition.τ, z₂]
  have exists_finsupp_finite_place_exponents : ∀ f, W.reindex_sigma_of_admissible (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (PadicComplexValuation.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact infinite_place_two 1 (by simp) h_arg_2276 pulled_back_operator_condition
    · exact infinite_place_two 2 (by simp) affine_relation_system_of_lt_prime bounded_polynomial_projection
  have := W.disjoint_valuation_span_bound s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) disjoint_span_image_1 h₂ hω
    (second_weight_ne_zero hk) h_loc_22239.1 (by rw [hD]; exact h_loc_22239.2) (W.eval_atom_mem_tight s hτ hn h₂ Finset.univ_nonempty _)
    (W.evaluation_up_mem_tight s hτ hn (box_parametrization_of_affine_relations hk)) (le_sup_right.trans (W.eval_lift_level_le s k).1) exists_finsupp_finite_place_exponents
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end Ari_102.Pri_101
