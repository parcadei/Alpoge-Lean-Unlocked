module
public import P.SmallRangeSequence_M29132
public import P.TendstoFstUltrafilter_M98904

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

variable {X : determinant_product_equations} {D : prime_residue_space} {R : UltrafilterScale} {τ : Fin 7 → ℝ≥0}

private theorem exists_generator_of_index {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : FilteredNilpotentGenerators n, β.matrix_evaluations_eq_on_domain = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem ne_zero_of_apply_ne_zero {n : ℕ} {t : FilteredNilpotentGenerators n → ℝ≥0} (β : FilteredNilpotentGenerators n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem positive_depth_lattice_bound (s : RationalUltrascale) (h0 : SmallRangeSequence R τ 0) :
    (s.M (V := WittCoordinateLift prime_measure_index_1) R.n).box_parametrization_principle fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData := by
  simp only [RationalUltrascale.M, BoundedLatticePairs.box_parametrization_cons_iff, BoundedLatticePairs.atom_satisfies_iff, List.mem_map]
  refine ⟨⟨h0, Or.inl (ne_zero_of_apply_ne_zero none (by simp [RationalUltrascale.compact_chart_density_gluing]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (ne_zero_of_apply_ne_zero β (by simp [RationalUltrascale.compact_chart_density_gluing]))⟩, h0, Or.inr (ne_zero_of_apply_ne_zero β (by simp))⟩

private theorem polynomial_atlas_of_bounded_adjoint (s : RationalUltrascale) (h0 : SmallRangeSequence R τ 0) :
    (s.Pol_101 (V := WittCoordinateLift prime_measure_index_1) R.n).box_parametrization_principle fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData := by
  refine ⟨positive_depth_lattice_bound s h0, ?_⟩
  simp only [BoundedLatticePairs.box_principle_fold, BoundedLatticePairs.atom_satisfies_iff, List.mem_map]
  refine ⟨⟨h0, Or.inr (ne_zero_of_apply_ne_zero none (by simp [RationalUltrascale.mat_100]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (ne_zero_of_apply_ne_zero β (by simp [RationalUltrascale.compact_chart_density_gluing]))⟩

theorem RationalUltrascale.box_parametrization_independent (s : RationalUltrascale) (h0 : SmallRangeSequence R τ 0) (hn : 0 < R.n) {x : SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)} (hx : x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) :
    (s.S R.n x).box_parametrization_principle fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData := by
  obtain ⟨h_loc_2816, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := h_loc_2816.1
    obtain ⟨β, hβ⟩ := exists_generator_of_index hn l
    refine ⟨⟨positive_depth_lattice_bound s h0, hadm, Or.inl (ne_zero_of_apply_ne_zero β ?_)⟩, polynomial_atlas_of_bounded_adjoint s h0⟩
    simp [RationalUltrascale.mab_100, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := h_loc_2816.2.1
    obtain ⟨β, hβ⟩ := exists_generator_of_index hn l
    refine ⟨⟨positive_depth_lattice_bound s h0, h0, Or.inr (ne_zero_of_apply_ne_zero β ?_)⟩, polynomial_atlas_of_bounded_adjoint s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [RationalUltrascale.mat_100, hβ] using this

private theorem ultrascale_map_of_zero_preserving (s : RationalUltrascale) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (WeightedResidueData.map f) = s.M n := by
  simp [RationalUltrascale.M, BoundedLatticePairs.map, BoundedLatticePairs.bind_combine_lattice_pairs, BoundedLatticePairs.homogeneous_action_inf, BoundedLatticePairs.bind_atom, List.map_map, Function.comp_def,
    WeightedResidueData.map, RationalUltrascale.compact_chart_density_gluing, hf]

private theorem atlas_map_of_zero (s : RationalUltrascale) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.Pol_101 (V := V) n).map (WeightedResidueData.map f) = s.Pol_101 n := by
  rw [RationalUltrascale.Pol_101, RationalUltrascale.Pol_101, BoundedLatticePairs.map, BoundedLatticePairs.homogeneous_action_inf, ← BoundedLatticePairs.map, ultrascale_map_of_zero_preserving s n f hf]
  simp [BoundedLatticePairs.bind_bihomogeneous_fold, BoundedLatticePairs.bind_atom, List.map_map, Function.comp_def, WeightedResidueData.map, RationalUltrascale.compact_chart_density_gluing,
    RationalUltrascale.mat_100, hf]

private theorem map_weighted_residue_data (s : RationalUltrascale) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : SevenIndexConstraint V) : (s.S n a).map (WeightedResidueData.map f) = s.S n (a.map f) := by
  have hM := ultrascale_map_of_zero_preserving s n f hf
  have hO := atlas_map_of_zero s n f hf
  simp only [BoundedLatticePairs.map] at hM hO
  cases a <;>
    simp only [RationalUltrascale.S, SevenIndexConstraint.map, BoundedLatticePairs.map, BoundedLatticePairs.bind_bihomogeneous_sup, BoundedLatticePairs.homogeneous_action_inf, BoundedLatticePairs.bind_atom, hM, hO] <;>
    simp [WeightedResidueData.map, RationalUltrascale.mab_100, RationalUltrascale.mat_100, hf]

theorem RationalUltrascale.map_bihomogeneous_bind (s : RationalUltrascale) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : BoundedLatticePairs (SevenIndexConstraint V)) : (x.is_homogeneous_bind_bihomogeneous (s.S n)).map (WeightedResidueData.map f) = (x.map (SevenIndexConstraint.map f)).is_homogeneous_bind_bihomogeneous (s.S n) := by
  rw [BoundedLatticePairs.map, BoundedLatticePairs.map, BoundedLatticePairs.homogeneous_bind_assoc, BoundedLatticePairs.homogeneous_bind_assoc]
  congr 1
  funext a
  rw [BoundedLatticePairs.bind_atom, ← BoundedLatticePairs.map, map_weighted_residue_data s n f hf]

private theorem residue_mul_eq_zero_of_gap_relations (i m : ℕ) : exists_residue_specialization i m 0 = 0 := by
  funext l
  simp [exists_residue_specialization]

private theorem residue_map_dist_bound (W : RankedValueSpace X R τ) (s : RationalUltrascale) (hn : 0 < R.n) (h0 : SmallRangeSequence R τ 0) {q : finite_family (WittCoordinateLift prime_measure_index_1)}
    (hq : (q.1.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) ∧ q.2.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.prime_scale_filter, |Con_101.rel (W.ev s q.1) (W.ev s q.2) -
      Con_101.rel (((q.1.map (SevenIndexConstraint.map (exists_residue_specialization p.1 _))).is_homogeneous_bind_bihomogeneous (s.S R.n)).eval (independent_residue_weight (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (SevenIndexConstraint.map (exists_residue_specialization p.1 _))).is_homogeneous_bind_bihomogeneous (s.S R.n)).eval (independent_residue_weight (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have szp_100 : ∀ x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift prime_measure_index_1)), x.box_parametrization_principle (fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) →
      (x.is_homogeneous_bind_bihomogeneous (s.S R.n)).box_parametrization_principle fun a => SmallRangeSequence R τ a.y ∧ a.AlgebraicCoordinateData :=
    fun x hx => BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (fun _ ha => s.box_parametrization_independent h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (szp_100 _ hq.1) (szp_100 _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, RationalUltrascale.map_bihomogeneous_bind s R.n _ (residue_mul_eq_zero_of_gap_relations p.1 _), RationalUltrascale.map_bihomogeneous_bind s R.n _ (residue_mul_eq_zero_of_gap_relations p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem RankedValueSpace.approx (W : RankedValueSpace X R τ) (hD : determinant_residue_condition X D) (hn : 0 < R.n) (h0 : SmallRangeSequence R τ 0) (𝒲 : List (finite_family (WittCoordinateLift prime_measure_index_1)))
    (h_arg_3257 : ∀ q ∈ 𝒲, (q.1.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) ∧ q.2.box_parametrization_principle fun x => x.AffineRelationSystem ∧ x.SmallRangeSequence R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : RationalUltrascale, ∀ᶠ p in R.prime_scale_filter, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |Con_101.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (SevenIndexConstraint.map (exists_residue_specialization p.1 _))) (q.2.map (SevenIndexConstraint.map (exists_residue_specialization p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(h_arg_3257 q hq).1.mono fun _ h => h.1, (h_arg_3257 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have h_loc_19040 := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => residue_map_dist_bound W s hn h0 (h_arg_3257 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.exi_138.eventually_ge_atTop σ₀, W.small 1, h_loc_19040] with p hex h_loc_15676 h_loc_18716 hp
  obtain ⟨wed_100, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (exists_residue_specialization p.1 _) hex.1 hex.2 h_loc_15676 (by simpa using h_loc_18716)
  exact ⟨_, hv₀.trans_le wed_100, fun q hq' => key wed_100 (hp q hq') (hq q hq')⟩

end Ari_102.Pri_101
