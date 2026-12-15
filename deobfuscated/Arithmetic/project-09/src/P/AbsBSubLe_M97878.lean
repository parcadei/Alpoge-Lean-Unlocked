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
  (LipschitzWith.mk_one fun y y' => (v.filtration_projection_properties y y').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y')).continuous

theorem abs_b_sub_le (y y' : Mri_100 𝔏) {n} (hn : v.compact_chart_density_gluing n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have h := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn v.map_origin_eq_zero
  rw [v.base_value_eq_zero, v.base_value_eq_zero, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral y y') dist_nonneg)

theorem continuous_local_term_of_density_zero {n} (hn : v.compact_chart_density_gluing n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n ProjectiveKobayashiChain.o) fun y y' =>
    (v.abs_b_sub_le y y' hn).trans_eq (mul_comm _ _)).continuous
end Place_1

namespace number_field_zeta_condition.ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {u : ℕ → ℕ} (P : S.d.UltrafilterValuationData R.U u S.lam)

abbrev prime_support_type : Type := {n ∈ P.v.B | P.v.compact_chart_density_gluing n = 0}

theorem translated_point_mem_zero_locus (g : ProjectiveVarieties_1) (n : prime_support_type P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.compact_chart_density_gluing n = 0} :=
  ⟨P.mul_vec_apply_mem_subring g _ n.2.1, (P.chart_density_transport g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties_1 (prime_support_type P) where
  smul g n := ⟨P.mv g n.1, translated_point_mem_zero_locus P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties_1 (prime_support_type P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def induced_hadamard_action (ι : S.X → Mri_100 P.𝔏) : S.HadamardAction :=
  haveI := P.v.density_fiber_closed_convex.hadamard_space_projective_chain
  { B := prime_support_type P
    ν := fun x => ⟨P.v.exists_fixed_tripotent_of_idempotent (ι x), P.v.coordinate_mem_first_power _, (P.v.filtration_projection_properties (ι x) (ι x)).2.1⟩
    modular_matrix_entry := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → Mri_100 P.𝔏} (h : PreservesConePairing ι) (exists_maximal_ideal_of_valuation : ∀ x, (ι x).exists_maximal_ideal_of_valuation = ι x)
  (val : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → ι x = P.cls y)

include h exists_maximal_ideal_of_valuation val in
theorem induced_hadamard_equivariant_radial_contraction : (induced_hadamard_action P ι).EquivariantRadialContraction := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.finite_place_discrepancy).continuous
  have base : ((induced_hadamard_action P ι).ν 0).1 = ProjectiveKobayashiChain.o := by
    change P.v.exists_fixed_tripotent_of_idempotent (ι 0) = ProjectiveKobayashiChain.o
    rw [h.exists_bounded_local_ideal_expansion, P.v.valuation_transform_zero]
  have h_loc_4961 : ∀ (g : ProjectiveVarieties_1) (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toNormalizedMeasureAction.aeval_preserves_congruence (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.aeval_preserves_congruence g).1 (ContinuousMeasure_2.scale_bounded_action sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuous_ext_of_dense (f := fun x => P.v.exists_fixed_tripotent_of_idempotent (ι (g • x))) (g := fun x => P.mv g (P.v.exists_fixed_tripotent_of_idempotent (ι x)))
      (P.v.continuous_fixed_tripotent.comp (cont.comp (isometry_smul_1 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_fixed_tripotent.comp cont)) (fun x c y hy sl => ?_) x
    rw [h_loc_4961 g x c y hy sl, val x c y hy sl, P.equivariant_permutation c y g sl]
  · exact (P.v.filtration_projection_properties (ι x) (ι y)).1.trans_eq (by rw [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.finite_place_discrepancy])
  · change dist (P.v.exists_fixed_tripotent_of_idempotent (ι x)) ((induced_hadamard_action P ι).ν 0).1 = _
    rw [base, P.v.dist_basepoint_eq_filtration_value, exists_maximal_ideal_of_valuation, h.isi_100]
  · have := P.v.busemann_function_condition (ι x) p.1 q.1 t ht
    rwa [← P.v.density_fiber_closed_convex.convex_subtype_segment p q ht] at this
  · change P.v.b (ι x) ((induced_hadamard_action P ι).ν 0).1 = 0
    rw [base, P.v.base_value_eq_zero]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.bound_smul t 0, Mri_100.scalar_action_zero]
  · refine continuous_ext_of_dense (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_local_term_of_density_zero (g • p).2.2).comp (cont.comp (isometry_smul_1 g).continuous))
      ((P.v.continuous_local_term_of_density_zero p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [h_loc_4961 g x c y hy sl, val x c y hy sl, P.pairing_action_invariant c y g _ sl]
  · have := (P.v.filtration_projection_properties (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.finite_place_discrepancy] at this
    exact (le_abs_self _).trans this
  · have := (P.v.pairing_le_and_dist_sq_le (ι x) (ι z)).1
    rwa [exists_maximal_ideal_of_valuation, exists_maximal_ideal_of_valuation, h.matrix_family_bilinear_form] at this
  · have := (P.v.pairing_le_and_dist_sq_le (ι x) (ι x)).2 p.1 p.2.2
    rwa [exists_maximal_ideal_of_valuation, h.isi_100, ← base] at this

include h val in
theorem filtered_limit_comparison : FilteredLimitComparison u (induced_hadamard_action P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, scaled_pair_sum, sl, e⟩ := hy.exists_filtered_limit_model (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', extend_pair_index, sl', e'⟩ := hy'.exists_filtered_limit_model (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.local_measure_condition_3 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, scaled_pair_sum i, extend_pair_index i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.exists_fixed_tripotent_of_idempotent (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.exists_filtered_limit_model (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.exists_filtered_limit_model (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.subspace_filter_bound c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end number_field_zeta_condition.ResidueDerivationData

end Ari_102
