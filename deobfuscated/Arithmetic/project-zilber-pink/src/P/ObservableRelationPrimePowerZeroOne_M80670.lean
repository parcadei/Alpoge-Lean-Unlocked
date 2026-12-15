module

public import P.LambdaPowerBounds_M05787

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
export _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting (exists_reindex_fixing_independent bounded_filtration_displacement_le bounded_filtration_map_mem bounded_and_zero_smul equivariant_bound_of_indep reindex_fixed_of_fixed)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (filtration_level_of_weight_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

theorem exists_independent_directional_difference (hX : siegel_uniformization_1 X) (hi : Indep X Z) (f : Θ → ℤ) :
    siegel_uniformization_1 (valuation_of_directional_difference X fun ω => f (Z ω)) ∧ Indep (valuation_of_directional_difference X fun ω => f (Z ω)) Z :=
  hi.finite_polynomial_system_estimate hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem directional_difference_relation (f : Θ → ℤ) : observable_relation (valuation_of_directional_difference X fun ω => f (Z ω)) (exi_114 X Z) := fun ω ω' e => by
  simp only [valuation_of_directional_difference, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem observable_relation_prime_power_zero_one {A : characteristic_locus → Γ} : observable_relation A (exi_114 A Z) := fun _ _ e => congrArg Prod.fst e
theorem coordinate_pair_relation {A : characteristic_locus → Γ} : observable_relation Z (exi_114 A Z) := fun _ _ e => congrArg Prod.snd e
theorem random_variable_relation_refl : observable_relation Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : Tow_100 W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} {Θ : Type}
  {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

theorem reindex_add_fixed (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {X' : characteristic_locus → ZMod q}
    (hX' : siegel_uniformization_1 X') (hi' : Indep X' (exi_114 X Z)) {g : residue_coordinate_space} (coordinate_variable : prime_power_lift_condition_reindex g X = fun ω => X ω + X' ω)
    (h_loc_175 : prime_power_lift_condition_reindex g X' = X') (coordinate_directional_data : prime_power_lift_condition_reindex g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : bou_100 Z y) :
    dist (g • (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ y)))
      (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have successor_subspace := (exists_independent_directional_difference hX hi f).1
  have even_coordinate_form := directional_difference_relation (X := X) (Z := Z) f
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g (valuation_of_directional_difference X fun ω => f (Z ω)) = fun ω => valuation_of_directional_difference X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [prime_power_lift_condition_reindex, Function.comp_apply, valuation_of_directional_difference, show X (g.1.symm ω) = _ from
      congrFun coordinate_variable ω, show Z (g.1.symm ω) = _ from congrFun coordinate_directional_data ω, add_right_comm]
  have fb : bou_100 (exi_114 X Z) (yo (valuation_of_directional_difference X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ successor_subspace, reindex_fixed_of_fixed even_coordinate_form hg]
  have exists_map_of_commuting_action : bou_100 (exi_114 X Z) y := fun g' hg => hy g' (reindex_fixed_of_fixed coordinate_pair_relation hg)
  rw [(indep_dist_and_assoc hi' ((mem_polar_cone_of_local hX'.1).smul _) (bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) _) fb exists_map_of_commuting_action).2, smul_box_add,
    smul_box_add, smul_comm, smul_local_observable g hX'.1, h_loc_175, h.eqv g _ successor_subspace, pow_mul_pow_mem, hy g coordinate_directional_data]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero, binary_sum_comm (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X'), binary_sum_comm (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X')]
  exact h.up _ _ (uniform_pair_iff.2 ⟨successor_subspace, hX', (hi'.mono random_variable_relation_refl even_coordinate_form).symm⟩)

theorem rank_preserving_evaluation_estimate (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : bou_100 Z y) {L : RankPreservingEvaluation W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : bou_100 (exi_114 X Z) u)
    (hs : finite_lattice_configuration L ν ϑ R τ D (exi_114 X Z) (fun i => yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (nonnegative_scale_3 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : characteristic_locus → ZMod q, siegel_uniformization_1 X' → nonnegative_scale_3 η lam * dist (witt_lift_matrix_condition W X') ((witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a) ≤ τ) :
    observable_family_close (δ + 2 * τ + D) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X u)) fun X => nonnegative_scale_3 η lam • witt_lift_matrix_condition W X := by
  obtain ⟨X', h_arg_8250, h_loc_13014⟩ := exists_independent_subset_rank_bound (ZMod q) (hX.1.exi_114 hi.2.1)
  have i₂ : Indep X (exi_114 X' Z) := (h_loc_13014.indep_pair_reassoc hi).2
  obtain ⟨uS, coefficient_ring_hom_1⟩ := i₂.finite_polynomial_system_estimate hX fun w => Equiv.addRight w.1
  obtain ⟨g, coordinate_variable, stable_under_block_det⟩ := exists_reindex_fixing_independent hX uS i₂ coefficient_ring_hom_1
  have coordinate_variable : prime_power_lift_condition_reindex g X = fun ω => X ω + X' ω := coordinate_variable
  have h_loc_175 : prime_power_lift_condition_reindex g X' = X' := funext fun ω => congrArg Prod.fst (congrFun stable_under_block_det ω)
  have coordinate_directional_data : prime_power_lift_condition_reindex g Z = Z := funext fun ω => congrArg Prod.snd (congrFun stable_under_block_det ω)
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X') := (mem_polar_cone_of_local h_arg_8250.1).smul _
  have fa : bou_100 X' (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X') := bounded_and_zero_smul (bounded_parameter_set_of_loc h_arg_8250.1) _
  have mab_100 : dist (nonnegative_scale_3 η lam • (witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a) (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X') ≤ τ := by
    rw [MetricCone.dist_smul_smul, dist_comm]; exact clip X' h_arg_8250
  have rc : filtration_level_condition (nonnegative_scale_3 η lam • (witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a) R := ((filtration_level_of_weight_bound a _).smul _).mono ha
  generalize nonnegative_scale_3 η lam • (witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a = c at mab_100 rc
  have mv : ∀ z, dist (g • (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ z)) (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [displacement_le_add_twice_dist g (c ⊞₂ z) (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using dist_translate_scaled_sum c z (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.eq_constant_of_derivations_eq_zero c) g
    (δ + 2 * τ) h_arg_8250 h_loc_13014 (fun _ => ⟨nonarchimedean_sum_le_one_mul, fa, rc, mab_100⟩) nonarchimedean_sum_le_one_mul fa
    ((L.filtration_level_eval_bind_iff 0).1 (by rwa [L.eval_bind_constant])) (by simp [L.filtration_mass_trivial_eq_zero]) (by simp [L.filtration_mass_trivial_eq_zero])
    (fun _ => by rw [L.eval_bind_constant]; linarith) (by rw [L.eval_bind_constant]; linarith)
    fun i => mv _ (reindex_add_fixed h hX hi h_arg_8250 h_loc_13014 coordinate_variable h_loc_175 coordinate_directional_data (f i) hy)
  have h_loc_2321 : prime_power_lift_condition_reindex g (exi_114 X' X) = exi_114 X' fun ω => X ω + X' ω := by
    show exi_114 (prime_power_lift_condition_reindex g X') (prime_power_lift_condition_reindex g X) = _; rw [h_loc_175, coordinate_variable]
  have f₁ : observable_relation (exi_114 X' X) (exi_114 X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := bounded_filtration_displacement_le (g := g) (Z := exi_114 X' X) (by rw [h_loc_2321]; exact f₁)
    (by rw [h_loc_2321]; exact fun _ _ e => by simp_all) (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ u)
  rw [filtration_map_independent_sum h_loc_13014 observable_relation_prime_power_zero_one nonarchimedean_sum_le_one_mul fa hu, smul_box_add, smul_comm, smul_local_observable g h_arg_8250.1, h_loc_175] at pm
  obtain ⟨eq, signed_prime_index⟩ := equivariant_extension_spec hX (bounded_filtration_map_mem X u)
  refine equivariant_bound_of_indep eq (fun g' E hE => by rw [smul_comm, smul_local_observable g' hE.1])
    (uniform_pair_iff.2 ⟨hX, h_arg_8250, i₂.mono random_variable_relation_refl observable_relation_prime_power_zero_one⟩) ?_
  rw [← coordinate_variable, residue_reindex_eq_smul (bounded_filtration_map_mem X u), signed_prime_index, binary_sum_comm _ (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X'), binary_sum_comm (filtration_level_condition_bounded_filtration_map X u)]
  exact pm.trans move

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
