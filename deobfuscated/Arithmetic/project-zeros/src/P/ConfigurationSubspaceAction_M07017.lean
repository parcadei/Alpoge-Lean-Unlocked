module

public import P.SeparatedScaleBounds_M23067
public import P.ValCongrOfEqOnSupport_M58202
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.ExistsCommonExceptionalInteger_M40893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.FiniteCounting_2 MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem configuration_subspace_action {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : residue_index_sets_compatible g I I') {u : w.A.M.F}
    (h : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F I) Unit (u.step a)) :
    ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, h_loc_2541, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [permute_prime_index] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm prime_measure_index := ⟨permute_prime_index τ, permute_prime_index τ, hinv, hinv⟩
  have hσ : ∀ n, SizedAtLeastTwo.size (σ n) = SizedAtLeastTwo.size n := fun _ => rfl
  have h_cont_63 : g.1 = residue_space_permutation σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (size_symm_eq hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := h_loc_2541
  have h₁ : (exists_integral_tuple_of_valuation_bound I).move g.1 = exists_integral_tuple_of_valuation_bound I' := by rw [h_cont_63, integral_tuple_move_eq_image hσ I, hI]
  have h₂ : (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I' := by rw [h_cont_63, exceptional_integer_move_eq_image hσ I, hI]
  intro a
  rw [smul_step]
  exact int_102.Hom.exists_eventual_affine_exponent (φ := w.A.act.hom g) (fun U hU => int_102.GeneratedSublattice.gen (action_mem_configuration_subspaces h₁ h₂ hU)) (h a)

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1
