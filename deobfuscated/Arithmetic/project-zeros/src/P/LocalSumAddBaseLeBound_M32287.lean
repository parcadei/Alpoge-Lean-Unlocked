module
public import P.IntegrableCompStep_M80470

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem pairwise_projective_cross_products_ne {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    projective_point_matrix (V.equivFin.symm v).1 0 0 * projective_point_matrix (V.equivFin.symm w).1 0 1 ≠
      projective_point_matrix (V.equivFin.symm v).1 0 1 * projective_point_matrix (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have eva_108 : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at eva_108 ⊢
  generalize (V.equivFin.symm w).1 = t at eva_108 ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [projective_point_matrix, eq_comm]

theorem integrable_comp_step_2 {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (c : FixedPairDecomposition M) (f : SaturatedSiegelFamilyData M → ℝ)
    (htop : f (SaturatedSiegelFamilyData.const ⊤) = 0) (hbot : f (SaturatedSiegelFamilyData.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_le_5392 : ∀ 𝔟 : SaturatedSiegelFamilyData M, 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ := fun 𝔟 =>
    SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_top_apply]; exact le_top
  have h_loc_21221 : ∀ 𝔟 : SaturatedSiegelFamilyData M, SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedSiegelFamilyData.le_iff_pointwise.2 fun e => by rw [SaturatedSiegelFamilyData.const_bot_apply]; exact bot_le
  have house_zero_2 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedSiegelFamilyData.const ⊤ :=
        le_antisymm (h_le_5392 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedSiegelFamilyData.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_loc_21221 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, house_zero_2 a ha, norm_zero]

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem ultrascale_sqrt_bound {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (V : Finset (OnePoint (prime_field_alg_closure P))) (q : ℕ) :
    (Z.restrict_model 𝔟).coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q ≤ 𝔟.coefficient_bound_of_algebraic_independence := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.model_transform_bounds h
  have dif_105 : ∀ s : OnePoint (prime_field_alg_closure P), (projective_point_matrix s).det ≠ 0 := fun s => by
    rw [det_projective_point_matrix]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.restrict_model 𝔟).tendsto_finite_rank_measure_1 (fun i : Fin V.card => projective_point_matrix (V.equivFin.symm i).1)
    (fun _ => dif_105 _) (pairwise_projective_cross_products_ne V) (fun _ => q)
    (fun i => Z.model_fiber_subspace 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix (V.equivFin.symm i).1) q ⊓
      Z.model_fiber_subspace 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.exi_111 - ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.model_fiber_le_restricted_space h _ q), valuation_pow_degree_le_of_total_degree_le]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, Fin_101.eta_100 (M := M) (𝔟.b (e + Q)) ≤ Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.model_fiber_subspace 𝔟 (V.equivFin.symm i).1 q).exi_108
        (induced_rectangular_matrix (projective_point_matrix (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.eventually_exists_bounded_ratio_multiplier_1 _).symm.le.trans (Fin_101.subspace_measure_strict_mono.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← int_102.Sub.map_le_iff_le_comap_2]
    exact le_iSup (fun m => (Z.restrict_siegel_family 𝔟 m).map (induced_rectangular_matrix (projective_point_matrix (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.tendsto_of_controlled_product.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).b e)) Filter.atTop
      (nhds (Z.restrict_model 𝔟).coefficient_bound_of_algebraic_independence) := by
    have := hfd.tendsto_of_controlled_product
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.exi_111)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem local_sum_add_base_le_bound (c : FixedPairDecomposition M) (V : Finset (OnePoint (prime_field_alg_closure P))) (q : ℕ) :
    (Z.restrict_fixed_pair c).coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_neighborhood_condition c x q ≤ c.coefficient_bound_of_algebraic_independence := by
  have h_loc_10644 : MeasureTheory.Integrable fun a => (Z.restrict_model (c.step a)).coefficient_bound_of_algebraic_independence :=
    integrable_comp_step_2 (Z.restrict_fixed_pair c) SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound _).2 (SaturatedSiegelFamilyData.const_condition_and_bound _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence :=
    integrable_comp_step_2 c SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound _).2 (SaturatedSiegelFamilyData.const_condition_and_bound _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.integrable_step_valuation c x q
  unfold FixedPairDecomposition.coefficient_bound_of_algebraic_independence valuation_neighborhood_condition
  change (∫ a, (Z.restrict_model (c.step a)).coefficient_bound_of_algebraic_independence) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.integrable_step_valuation c x q,
    ← MeasureTheory.integral_add h_loc_10644 hs]
  exact MeasureTheory.integral_mono (h_loc_10644.add hs) hc fun a => Z.ultrascale_sqrt_bound (c.deg a) V q

end GradedCoefficientSystem

end com_125.Field
