import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace exists_residue_approximation_2

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Q : ℕ} {Δ : Type}

theorem observable_reindex_eq {Z : characteristic_locus → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (int_109 : Loc Z) (ha : bou_100 Z a)
    {V : characteristic_locus → ℤ} (hV : Loc V) {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g Z = Z) :
    g • scaled_integer_observable Z x a l V = scaled_integer_observable Z x a l (prime_power_lift_condition_reindex g V) := by
  have loc : Loc (valuation_of_directional_difference (x ∘ Z) V) := (int_109.exi_114 hV).smooth_curve_pair_function fun ω ω' h => by
    simp only [exi_114, valuation_of_directional_difference, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [scaled_integer_observable, scaled_integer_observable, smul_bounded_filtration_map, smul_box_add, ha g hg, smul_comm, smul_local_observable g loc]
  have move : prime_power_lift_condition_reindex g (valuation_of_directional_difference (x ∘ Z) V) = valuation_of_directional_difference (x ∘ prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g V) := rfl
  rw [move, hg]

end exists_residue_approximation_2

open exists_residue_approximation_2 in
theorem residue_approximation_exists : exists_residue_approximation_2 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hs.loc
  have h_loc_4578 : bou_100 E₀ (scaled_integer_observable Z x a l (exists_uniform_adjoint_residual_bound E₀)) :=
    (bounded_filtration_map_mem (exists_uniform_adjoint_residual_bound E₀) _).mono fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h]
  obtain ⟨eqv, -⟩ := equivariant_extension_spec h₀ h_loc_4578
  refine ⟨transport_along_observable E₀ (scaled_integer_observable Z x a l (exists_uniform_adjoint_residual_bound E₀)), eqv, fun E hE h_loc_17204 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.exi_114 i₀.2.1) (h_loc_17204.1.exi_114 h_loc_17204.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep i₀ h_loc_17204 (FiniteMeasureModels.uniformizations_equivalent h₀ hE) fun _ => rfl)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have coordinate_directional_data : prime_power_lift_condition_reindex g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← pow_mul_pow_mem, residue_reindex_eq_smul h_loc_4578, observable_reindex_eq l hs.loc hs.fix (i₀.1.smooth_curve_pair_function fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h]) coordinate_directional_data]
  rfl

end w_arith.E.PrimePowerResidues
