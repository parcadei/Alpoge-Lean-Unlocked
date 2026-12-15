module

public import P.PowUnit_M38715
public import P.RelSupAddRelInf_M21322
public import P.BasePowMono_M19577
import P.NonposOfMidpointConvexZeroEndpoints_M82397

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.valuation_descent
open Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem scaled_power_mem (φ : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ∈ T.C ι := T.iterate_mem_ratio_closure φ _ origin_mem_unit_cone_1

theorem scale_scale_pow (s t : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic (s + t) (T.o.pow ι) := (matrix_pow_prod_add_single s t origin_mem_unit_cone_1).symm

theorem relative_measure_pow {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_transform_eq (-φ) origin_mem_unit_cone_1 (scaled_power_mem φ), scale_scale_pow, neg_add_cancel, zero_stage_eq_self origin_mem_unit_cone_1,
    T.matrix_family_identity (-φ) ⟨_, T.mem_valuation_subring_of_is_integral_2 ι⟩, neg_neg]
  exact (T.shift_bounds φ ι h).2

theorem rel_le_mul_card (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_monotone_left ho _).trans (relative_measure_pow h).le

theorem rel_pow_ne_top (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_le_mul_card ho h)

theorem relation_eq_lintegral (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.exists_monic_annihilator_of_commute S φ) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) := ENNReal.ofReal_toReal (rel_pow_ne_top ho h)

theorem filtration_comparison_nonneg (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.exists_monic_annihilator_of_commute S φ := ENNReal.toReal_nonneg

theorem scale_transform_mono (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.exists_monic_annihilator_of_commute S φ ≤ T.exists_monic_annihilator_of_commute S' φ :=
  ENNReal.toReal_mono (rel_pow_ne_top ho h) (T.rel_monotone_left le _)

theorem relative_add_of_le (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = T.rel S (T.exists_group_factorization φ B) + T.rel B (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) := by
  rw [← T.rel_sup_right_1 S, T.rel_add (le_sup_right : _ ≤ T.exists_group_factorization φ B) (sup_le_sup_right le _), exists_group_factorization, T.rel_sup_right_1,
    sup_comm S, T.rel_sup_left_of_le le_sup_right]

def exi_102 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) (T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ι))

theorem relative_mass_eq_add (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ι)) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) + exi_102 S φ ϑ := by
  have le : T.exists_uniform_valuation_bound_of_is_algebraic (φ + ϑ) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) := span_power_bound_antitone_1 (le_add_of_nonneg_right h) origin_mem_unit_cone_1
  rw [← T.rel_inf_right, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf_right, exi_102]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem relation_measure_le_card_mul (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : exi_102 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_monotone_left inf_le_right _).trans_eq ?_
  rw [← scale_scale_pow, rel_transform_eq φ origin_mem_unit_cone_1 (scaled_power_mem ϑ), relative_measure_pow h]

theorem relative_error_ne_top (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : exi_102 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relation_measure_le_card_mul S φ h)

theorem annihilator_relation_identity_1 (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (theta_pos_1 : 0 ≤ ϑ) :
    T.exists_monic_annihilator_of_commute S (φ + ϑ) - T.exists_monic_annihilator_of_commute S φ = (exi_102 S φ ϑ).toReal := by
  rw [exists_monic_annihilator_of_commute, relative_mass_eq_add S φ theta_pos_1, ENNReal.toReal_add (rel_pow_ne_top ho hφ) (relative_error_ne_top S φ theta_pos_1), exists_monic_annihilator_of_commute,
    add_sub_cancel_left]

theorem relation_mono_add_nonneg (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : exi_102 S φ ϑ ≤ exi_102 S (δ + φ) ϑ := by
  rw [exi_102, exi_102, ← rel_transform_eq δ ((T.C ι).inf_mem hS (scaled_power_mem φ)) (scaled_power_mem _), shift_inf δ hS (scaled_power_mem φ),
    scale_scale_pow, scale_scale_pow, add_assoc]
  exact T.rel_monotone_left (inf_le_inf_right _ (T.ackermann_iterate_bound δ hδ S hS)) _

theorem filtration_inf_bound (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    exi_102 S φ ϑ = T.rel (T.o.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (T.exists_uniform_valuation_bound_of_is_algebraic ϑ (T.o.pow ι)) := by
  have hφ := T.iterate_mem_ratio_closure (-φ) S hS
  rw [← rel_transform_eq φ ((T.C ι).inf_mem origin_mem_unit_cone_1 hφ) (scaled_power_mem _), shift_inf φ origin_mem_unit_cone_1 hφ, ← matrix_pow_prod_add_single _ _ hS,
    add_neg_cancel, zero_stage_eq_self hS, scale_scale_pow, inf_comm, exi_102]

theorem continuous_on_filtration_profile (ho : S ≤ T.o.pow ι) : ContinuousOn (T.exists_monic_annihilator_of_commute S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := annihilator_relation_identity_1 ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := exi_102 S x (y - x))]
  · have := annihilator_relation_identity_1 ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (relation_measure_le_card_mul S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convex_on_rank_profile (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.exists_monic_annihilator_of_commute S) := by
  refine convex_on_of_midpoint (continuous_on_filtration_profile ho) fun c h h₀ hc => ?_
  have h₁ := annihilator_relation_identity_1 ho hc h₀
  have h₂ := annihilator_relation_identity_1 ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (relative_error_ne_top S _ h₀) (relation_mono_add_nonneg hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_relation_of_nonneg (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => exi_102 S φ t) atTop (𝓝 (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S))) := by
  have lim := (tendsto_relation_of_factorizations hS (T.iterate_mem_ratio_closure t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := relative_add_of_le (T.ackermann_iterate_bound t ht S hS) (φ + t)
  rw [relative_mass_eq_add S φ ht, add_comm φ t, ← scale_scale_pow, rel_transform_eq t hS (scaled_power_mem φ), add_comm] at e
  change T.rel (T.exists_group_factorization (φ + t) S) (T.exists_group_factorization (φ + t) (T.exists_uniform_valuation_bound_of_is_algebraic t S)) = exi_102 S φ t
  rw [(ENNReal.add_left_inj (rel_pow_ne_top ho hφ)).1 e, add_comm φ t, exists_group_factorization, sup_comm, exists_group_factorization,
    T.rel_sup_left_of_le le_sup_right]

theorem rel_scale_ne_top (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_relation_of_nonneg hS ho ht) fun φ => relation_measure_le_card_mul S φ ht)

variable (T) in
def lie_representation_of_adjoint_generation (S : T.Sub ι) : ℝ := (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic 1 S)).toReal

theorem adjoint_generation_nonneg (S : T.Sub ι) : 0 ≤ lie_representation_of_adjoint_generation T S := ENNReal.toReal_nonneg

theorem measure_scaled_span (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) = ENNReal.ofReal (t * lie_representation_of_adjoint_generation T S) := by
  have lin := positive_additive_map_apply (l := fun a => (T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [lie_representation_of_adjoint_generation, ← lin, ENNReal.ofReal_toReal (rel_scale_ne_top hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_scale_ne_top hS ho ha) (rel_scale_ne_top hS ho hb),
      T.rel_add (span_power_bound_antitone_1 (le_add_of_nonneg_right hb) hS) (T.ackermann_iterate_bound a ha S hS), matrix_pow_prod_add_single a b hS,
      rel_transform_eq a hS (T.iterate_mem_ratio_closure b S hS)]

theorem profile_increment_limit (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.exists_monic_annihilator_of_commute S (φ + t) - T.exists_monic_annihilator_of_commute S φ) atTop (𝓝 (t * lie_representation_of_adjoint_generation T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_scale_ne_top hS ho ht)).comp (tendsto_relation_of_nonneg hS ho ht)
  rw [measure_scaled_span hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (adjoint_generation_nonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (annihilator_relation_identity_1 ho hφ ht).symm)

theorem tendsto_annihilator_ratio (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.exists_monic_annihilator_of_commute S φ / φ) atTop (𝓝 (lie_representation_of_adjoint_generation T S)) := by
  refine ratio_limit_of_increment_limit (convex_on_rank_profile hS ho) (filtration_comparison_nonneg S) (fun φ hφ => ?_)
    (by simpa using profile_increment_limit hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (adjoint_generation_nonneg S)) ?_
  rw [← measure_scaled_span hS ho hφ]
  exact T.rel_antitone_right_1 S ((transform_le_transform_iff φ hS origin_mem_unit_cone_1).2 ho)

theorem adjoint_generation_mono (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : lie_representation_of_adjoint_generation T S ≤ lie_representation_of_adjoint_generation T S' :=
  le_of_tendsto_of_tendsto (tendsto_annihilator_ratio hS (le.trans ho)) (tendsto_annihilator_ratio hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (scale_transform_mono ho le hφ) hφ)

theorem lie_representation_add (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    lie_representation_of_adjoint_generation T (S ⊔ S') + lie_representation_of_adjoint_generation T (S ⊓ S') = lie_representation_of_adjoint_generation T S + lie_representation_of_adjoint_generation T S' := by
  have e := T.rel_sup_add_rel_inf (T.ackermann_iterate_bound 1 zero_le_one S hS) (T.ackermann_iterate_bound 1 zero_le_one S' hS')
  rw [← transform_sup 1 hS hS', ← shift_inf 1 hS hS'] at e
  rw [lie_representation_of_adjoint_generation, lie_representation_of_adjoint_generation, lie_representation_of_adjoint_generation, lie_representation_of_adjoint_generation, ← ENNReal.toReal_add (rel_scale_ne_top hS ho zero_le_one)
    (rel_scale_ne_top hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_scale_ne_top ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_scale_ne_top ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem map_le_pow_of_le_pow (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (int_102.Sub.map_monomial_1 g ho).trans (int_102.Sub.map_pow_le_pow_1 g _)

theorem inf_matrix_preimage_bot_mem (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ int_102.Sub.exi_108 g ⊥ ∈ T.C ι :=
  T.subspace_correspondence_inf_matrix g S hS ⊥ (T.bot_mem' κ)

theorem lie_representation_inf_kernel (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    lie_representation_of_adjoint_generation T S = lie_representation_of_adjoint_generation T (S.map g) + lie_representation_of_adjoint_generation T (S ⊓ int_102.Sub.exi_108 g ⊥) := by
  have e : T.rel (S ⊓ int_102.Sub.exi_108 g ⊥) (T.exists_uniform_valuation_bound_of_is_algebraic 1 S) =
      T.rel (S ⊓ int_102.Sub.exi_108 g ⊥) (T.exists_uniform_valuation_bound_of_is_algebraic 1 (S ⊓ int_102.Sub.exi_108 g ⊥)) := by
    rw [scale_inf_comap 1 g hS (T.bot_mem' κ), transform_bot_1]
    exact T.rel_eq_of_inf_eq (by rw [inf_comm (T.exists_uniform_valuation_bound_of_is_algebraic 1 S), ← inf_assoc, inf_right_idem])
  rw [lie_representation_of_adjoint_generation, T.rel_eq_map_add_kernel g (T.ackermann_iterate_bound 1 zero_le_one S hS), e, ← map_end_pow_apply 1 g hS, ENNReal.toReal_add
    (rel_scale_ne_top (T.matrix_mem_1 g S hS) (map_le_pow_of_le_pow g ho) zero_le_one)
    (rel_scale_ne_top (inf_matrix_preimage_bot_mem g hS) (inf_le_left.trans ho) zero_le_one), lie_representation_of_adjoint_generation, lie_representation_of_adjoint_generation]

theorem rel_shift_eq (h : T.PrincipalPartBasis S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) = T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) := by rw [← h.2.2 t ht, T.rel_inf_right]

theorem minor_invariant_eq (h : T.PrincipalPartBasis S) : T.exi_111 S = lie_representation_of_adjoint_generation T S := by rw [exi_111, rel_shift_eq h zero_le_one, lie_representation_of_adjoint_generation]

theorem principal_part_measure_formula (h : T.PrincipalPartBasis S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic t S) = ENNReal.ofReal (t * T.exi_111 S) := by rw [measure_scaled_span h.1 h.2.1 ht, minor_invariant_eq h]

end Ari_102.valuation_descent
