module
public import P.IsIntegralOfPrimeLocalTests_M22940

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102
open MetricCone

namespace Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem continuous_fixed_tripotent : Continuous v.exists_fixed_tripotent_of_idempotent :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.filtration_projection_properties y y').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y')).continuous

theorem abs_b_sub_le (y y' : Mri_100 𝔏) {n} (hn : v.compact_chart_density_gluing n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have key := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn v.map_origin_eq_zero
  simp only [v.base_value_eq_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y') dist_nonneg)

theorem continuous_local_term_of_density_zero {n} (hn : v.compact_chart_density_gluing n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n ProjectiveKobayashiChain.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.abs_b_sub_le y y' hn).continuous
end Place_1

namespace number_field_zeta_condition.ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {u : ℕ → ℕ} (P : S.d.UltrafilterValuationData R.U u S.lam)

abbrev prime_support_type : Type := {n ∈ P.v.B | P.v.compact_chart_density_gluing n = 0}

theorem translated_point_mem_zero_locus (g : ProjectiveVarieties_1) (n : prime_support_type P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.compact_chart_density_gluing n = 0} :=
  ⟨P.mul_vec_apply_mem_subring g _ n.2.1, (P.chart_density_transport g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties_1 (prime_support_type P) where
  smul g n := ⟨P.mv g n.1, translated_point_mem_zero_locus P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties_1 (prime_support_type P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def induced_hadamard_action (ι : S.X → Mri_100 P.𝔏) : S.HadamardAction :=
  haveI := P.v.density_fiber_closed_convex.hadamard_space_projective_chain
  { B := prime_support_type P
    ν := fun x => ⟨P.v.exists_fixed_tripotent_of_idempotent (ι x), P.v.coordinate_mem_first_power _, (P.v.filtration_projection_properties (ι x) (ι x)).2.1⟩
    modular_matrix_entry := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → Mri_100 P.𝔏} (h : PreservesConePairing ι) (exists_maximal_ideal_of_valuation : ∀ x, (ι x).exists_maximal_ideal_of_valuation = ι x)
  (val : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → ι x = P.cls y)

include h exists_maximal_ideal_of_valuation val in
theorem induced_hadamard_equivariant_radial_contraction : (induced_hadamard_action P ι).EquivariantRadialContraction := by
  have h_loc_7631 : Continuous ι := (Isometry.of_dist_eq h.finite_place_discrepancy).continuous
  have dist_segment_le_max {x : S.X} {c y} (g : ProjectiveVarieties_1) (hy : S.SubmoduleLimitModel y x.1) (sl : S.A.is_scale_bounded_sequence S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toNormalizedMeasureAction.aeval_preserves_congruence (g i) (y i) :=
    val (g • x) c _ (SubmoduleLimitModel.aeval_preserves_congruence hy g).1 (ContinuousMeasure_2.scale_bounded_action sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuous_ext_of_dense (f := fun x => P.v.exists_fixed_tripotent_of_idempotent (ι (g • x))) (g := fun x => P.mv g (P.v.exists_fixed_tripotent_of_idempotent (ι x)))
      (P.v.continuous_fixed_tripotent.comp (h_loc_7631.comp (isometry_smul_1 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_fixed_tripotent.comp h_loc_7631)) (fun x c y hy sl => ?_) x
    simp only [dist_segment_le_max g hy sl, val x c y hy sl, P.equivariant_permutation c y g sl]
  · show dist (P.v.exists_fixed_tripotent_of_idempotent (ι x)) (P.v.exists_fixed_tripotent_of_idempotent (ι y)) ≤ dist x y
    exact (P.v.filtration_projection_properties _ _).1.trans_eq (by rw [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.finite_place_discrepancy])
  · show dist (P.v.exists_fixed_tripotent_of_idempotent (ι x)) (P.v.exists_fixed_tripotent_of_idempotent (ι 0)) = isi_100 x
    rw [h.exists_bounded_local_ideal_expansion, P.v.valuation_transform_zero, P.v.dist_basepoint_eq_filtration_value, exists_maximal_ideal_of_valuation, h.isi_100]
  · have key := P.v.busemann_function_condition (ι x) p.1 q.1 t ht
    rwa [← P.v.density_fiber_closed_convex.convex_subtype_segment p q ht] at key
  · show P.v.b (ι x) (P.v.exists_fixed_tripotent_of_idempotent (ι 0)) = 0
    rw [h.exists_bounded_local_ideal_expansion, P.v.valuation_transform_zero, P.v.base_value_eq_zero]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.bound_smul t 0, Mri_100.scalar_action_zero]
  · refine continuous_ext_of_dense (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_local_term_of_density_zero ((P.chart_density_transport g _).trans p.2.2)).comp (h_loc_7631.comp (isometry_smul_1 g).continuous))
      ((P.v.continuous_local_term_of_density_zero p.2.2).comp h_loc_7631) (fun x c y hy sl => ?_) x
    simp only [dist_segment_le_max g hy sl, val x c y hy sl, P.pairing_action_invariant c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.filtration_projection_properties (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.finite_place_discrepancy] at key
  · have key := (P.v.pairing_le_and_dist_sq_le (ι x) (ι z)).1
    rwa [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.matrix_family_bilinear_form] at key
  · have key := (P.v.pairing_le_and_dist_sq_le (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.exists_fixed_tripotent_of_idempotent (ι x)) ^ 2 ≤ dist p.1 (P.v.exists_fixed_tripotent_of_idempotent (ι 0)) ^ 2 + isi_100 x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [exists_maximal_ideal_of_valuation] at key
    rwa [h.exists_bounded_local_ideal_expansion, P.v.valuation_transform_zero, ← h.isi_100]

private theorem SubmoduleLimitModel.exists_bounded_approximating_sequence {x : S.root_coroot_span} {y : ℕ → S.A.M.F} (hy : S.SubmoduleLimitModel y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.SubmoduleLimitModel w x ∧ (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.is_scale_bounded_sequence S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, ope_100, weighted_idempotent_presentation⟩ := hy.exists_filtered_limit_model (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, ope_100, weighted_idempotent_presentation.and eq⟩

include h val in
theorem filtered_limit_comparison : FilteredLimitComparison u (induced_hadamard_action P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, ope_100, weighted_idempotent_presentation⟩ := hy.exists_bounded_approximating_sequence (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', h_le_2242, h_arg_235⟩ := hy'.exists_bounded_approximating_sequence (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have exists_unique_adic_variable_lift : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.local_measure_condition_3 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(ope_100 J).1, (h_le_2242 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (exists_unique_adic_variable_lift.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw ope_100, ← val z _ w' hw' h_le_2242, ← h.smul] at lim
    refine lim.congr' ((weighted_idempotent_presentation.and (h_arg_235.and exists_unique_adic_variable_lift)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, ope_100, weighted_idempotent_presentation⟩ := hy.exists_filtered_limit_model (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, h_le_2242, h_arg_235⟩ := hy'.exists_filtered_limit_model (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.subspace_filter_bound c w w' e ope_100 h_le_2242
      ((ev.and (weighted_idempotent_presentation.and h_arg_235)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw ope_100, ← val z c w' hw' h_le_2242, ← h.box] at key
end number_field_zeta_condition.ResidueDerivationData

end Ari_102
