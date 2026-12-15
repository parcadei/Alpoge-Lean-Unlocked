module
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
import P.FinsetSumCharacterCongr_M94857

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : InseparableResidueComparison p γ) {N N' : WeightedIrreducibilityBounds p m}

private theorem indep_residue_coordinate_family (g : fib_100 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k.1) ω)
      (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) :=
  siegel_uniformization_1.alg_100 (E := exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) ((uniformization_of_basis_images (ι := ι) g d).comp
    (uniform_fibers_of_equiv (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem update_succ_le_succ {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace DerivationEmbeddingInvariance
include hγ

private theorem successive_stage_sum_identity {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j = (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) ⊞₂
      S.G γ (m + 1) (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) ∧
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.exists_additive_pairing_cone_2 (n := m + 1)
    (E := fun k : Fin d => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) (uniformization_of_basis_images (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.finset_sum_mem_cone fun k _ => hm k)).1⟩
  conv_lhs => rw [sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [uniformized_polar_family_bound flat (Finset.notMem_erase l _) fun k _ => hm k, binary_sum_comm]

private theorem restrict_sum_norm_succ {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g (Function.update j l (j l + 1))) = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j := by
  have eventually_norm_sub_fderiv_le_second_variable : ∀ k, siegel_uniformization_1 (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) := fun k => uniformization_of_residue_condition (ι := ι) (local_fraction_spec g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => dist_le_of_rare_residue_error p (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k.1) ω)
  let Z := dist_le_of_rare_residue_error p (j l) ∘ exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)
  have ind : Indep Z₁ (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) :=
    (indep_residue_coordinate_family (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : bou_100 Z₁ (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) :=
    (box_cone_and_is_closed_of_bounded_parameters Z₁).1.prime_power_fiber_scaling_finset_sum fun k hk =>
      (S.residue_error_compatibility hγ (hj k) (eventually_norm_sub_fderiv_le_second_variable k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := filtration_map_independent_sum ind (Z := Z) (fun _ _ e => congrArg (dist_le_of_rare_residue_error p (j l)) e)
    (S.successive_stage_sum_identity hγ hj l).2 fix ((S.residue_error_compatibility (j := j l + 1) hγ (by omega) (eventually_norm_sub_fderiv_le_second_variable l)).mono
      fun _ _ e => congrArg (dist_le_of_rare_residue_error p (j l + 1)) e)
  obtain ⟨v, v'⟩ := valuation_comparison_bound (ι := ι) (g := g) hj
  have toT : observable_relation (fun ω k => dist_le_of_rare_residue_error p (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k) ω)) (exi_114 Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [filtration_map_eq_of_mutual_observability (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.successive_stage_sum_identity hγ (update_succ_le_succ hj hl) l).1, (S.successive_stage_sum_identity hγ hj l).1, Function.update_self,
    finset_sum_character_congr_1 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.filtration_map_succ_eq hγ (by omega) (eventually_norm_sub_fderiv_le_second_variable l)]

private theorem irreducibility_pairing_antitone (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : bou_100 (prime_power_residue_function ι N) u) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N') u ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u := by
  refine rational_shift_diagonal_induction h le (P := fun M => matrix_family_bilinear_form (S.irreducibility_scalar γ ι M) u ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (prime_power_residue_function ι (exists_rational_shift_diagonal g j))).1 (box_cone_and_is_closed_of_bounded_parameters _).2
    (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (residue_observable_mono (ι := ι) hN))
  rw [S.eval_rational_shift hγ (update_succ_le_succ hj hl)]
  rw [S.eval_rational_shift hγ hj] at ih
  exact (up.trans_eq (congrArg (matrix_family_bilinear_form · u) (S.restrict_sum_norm_succ hγ hj hl))).trans ih

private theorem pairing_of_le_fg (h : N'.FG) (le : N ≤ N') :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.prime_profile_mem_and_norm_sq (ι := ι) hγ (fg_of_le_1 h le)
  refine le_antisymm ?_ (S.bilinear_form_irreducibility_scalars hγ h le)
  rw [matrix_family_pairing_comm, ← hn, ← pairing_self_eq_norm_sq]
  exact S.irreducibility_pairing_antitone hγ h le fix

theorem restrict_irreducible (h : N'.FG) (le : N ≤ N') : filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N') = S.irreducibility_scalar γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.prime_profile_mem_and_norm_sq (ι := ι) hγ (fg_of_le_1 h le)
  obtain ⟨mem, self, -, -, mab_100⟩ :=
    closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (prime_power_residue_function ι N)).1 (box_cone_and_is_closed_of_bounded_parameters _).2 (S.irreducibility_scalar γ ι N')
  rw [filtration_level_condition_bounded_filtration_map]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := mab_100 _ fix
  rw [dist_sq_eq_symm_integral] at a ⊢
  linarith [S.irreducibility_pairing_antitone hγ h le mem, self, hn, S.pairing_of_le_fg (ι := ι) hγ h le,
    matrix_family_pairing_comm (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N')]

private theorem irreducible_pairing_le (h : N.FG) (h' : N'.FG) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') ≤ pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ := by
  have up := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (prime_power_residue_function ι N)).1 (box_cone_and_is_closed_of_bounded_parameters _).2 (S.irreducibility_scalar γ ι N')).2.2.1 _
    (S.prime_profile_mem_and_norm_sq (ι := ι) hγ h).2.1
  rw [← filtration_level_condition_bounded_filtration_map, adjoint_commutator_estimate (prime_power_inf_measure (ι := ι) h h') (residue_observable_mono (ι := ι) inf_le_left)
    (S.prime_profile_mem_and_norm_sq (ι := ι) hγ h').2.1, S.restrict_irreducible hγ h' inf_le_right,
    S.pairing_of_le_fg hγ h inf_le_left] at up
  rwa [matrix_family_pairing_comm]

private theorem irreducibility_scalar_sup_inf (h : N.FG) (h' : N'.FG) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ ∧
    S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N' = S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : pri_101 p γ γ * weighted_pair_bound (N ⊔ N') ⊥ + pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ =
      pri_101 p γ γ * weighted_pair_bound N ⊥ + pri_101 p γ γ * weighted_pair_bound N' ⊥ := by
    rw [← mul_add, ← mul_add, sup_inf_bound_eq_sum h h']
  have n {M : WeightedIrreducibilityBounds p m} (hM : M.FG) := (S.prime_profile_mem_and_norm_sq (ι := ι) hγ hM).2.2
  have e {M M' : WeightedIrreducibilityBounds p m} (hM : M'.FG) (le : M ≤ M') := S.pairing_of_le_fg (ι := ι) hγ hM le
  set x := S.irreducibility_scalar γ ι N
  set y := S.irreducibility_scalar γ ι N'
  set s := S.irreducibility_scalar γ ι (N ⊔ N')
  set i := S.irreducibility_scalar γ ι (N ⊓ N')
  have le := S.irreducible_pairing_le (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (fg_of_le_1 h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    norm_add_sq_1 x y, norm_add_sq_1 s i, pairing_box_add_of_opposite (x ⊞₂ y) s i, pairing_box_add_of_opposite s x y, pairing_box_add_of_opposite i x y,
    matrix_family_pairing_comm (x ⊞₂ y) s, matrix_family_pairing_comm (x ⊞₂ y) i, matrix_family_pairing_comm x s, matrix_family_pairing_comm y s, matrix_family_pairing_comm i s,
    dist_sq_eq_symm_integral (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem pairing_scalars_eq_weight_inf (h : N.FG) (h' : N'.FG) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ :=
  (S.irreducibility_scalar_sup_inf hγ h h').1

theorem scalar_join_meet_identity (h : N.FG) (h' : N'.FG) :
    S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N' = S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N') :=
  (S.irreducibility_scalar_sup_inf hγ h h').2

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
