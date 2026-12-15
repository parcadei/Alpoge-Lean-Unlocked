module
public import P.ValuationExponentNonneg_M07124

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem integrable_comp_step_1 {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (c : FixedPairDecomposition M) (f : SaturatedSiegelFamilyData M → ℝ) (htop : f (SaturatedSiegelFamilyData.const ⊤) = 0)
    (hbot : f (SaturatedSiegelFamilyData.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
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

theorem integrable_step_valuation (c : FixedPairDecomposition M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q :=
  integrable_comp_step_1 c (fun 𝔟 => Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q) (Z.valuation_exponent_const_top x q) (Z.valuation_exponent_const_bot x q)

theorem neighborhood_value_nonneg (c : FixedPairDecomposition M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : 0 ≤ Z.valuation_neighborhood_condition c x q :=
  MeasureTheory.integral_nonneg fun a => Z.valuation_exponent_nonneg (c.deg a) x q

theorem valuation_neighborhood_monotone (c : FixedPairDecomposition M) (x : OnePoint (prime_field_alg_closure P)) : Monotone fun q => Z.valuation_neighborhood_condition c x q := fun _ _ h_loc_18293 =>
  MeasureTheory.integral_mono (Z.integrable_step_valuation c x _) (Z.integrable_step_valuation c x _)
    fun a => Z.valuation_exponent_mono (c.deg a) x h_loc_18293

end GradedCoefficientSystem

end com_125.Field
