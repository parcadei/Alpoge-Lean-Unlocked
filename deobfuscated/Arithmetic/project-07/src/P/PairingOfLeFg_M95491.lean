module
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
import P.FinsetSumCharacterCongr_M94857

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : InseparableResidueComparison p γ) {N N' : WeightedIrreducibilityBounds p m}

private theorem indep_residue_coordinate_family (g : fib_100 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k.1) ω) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) :=
  (uniform_pair_iff.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv (uniformization_of_basis_images (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace DerivationEmbeddingInvariance
include hγ

private theorem successive_stage_sum_identity {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j = (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) ⊞₂
      S.G γ (m + 1) (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) ∧
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) := by
  obtain ⟨ℒ, flat, sub, preserved_under_nonneg_shift, -⟩ := S.exists_additive_pairing_cone_2 (E := fun k : Fin d => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) (uniformization_of_basis_images g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (preserved_under_nonneg_shift _ (flat.finset_sum_mem_cone fun k _ => mem k)).1⟩
  rw [binary_sum_comm, ← uniformized_polar_family_bound flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]

private theorem restrict_sum_norm_succ {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g (Function.update j l (j l + 1))) = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j := by
  have eventually_norm_sub_fderiv_le_second_variable : ∀ k : Fin d, siegel_uniformization_1 (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k)) := fun k => uniformization_of_residue_condition (local_fraction_spec g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, preserved_under_nonneg_shift⟩ := S.successive_stage_sum_identity (ι := ι) (g := g) hγ hj l
  let Z₁ : characteristic_locus → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => dist_le_of_rare_residue_error p (j k.1) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k.1) ω)
  obtain ⟨fn, section_coordinate_bound⟩ := valuation_comparison_bound (ι := ι) (g := g) hj
  have toPair : observable_relation (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) (exi_114 Z₁ (dist_le_of_rare_residue_error p (j l) ∘ exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have twist_by_torsion : observable_relation (exi_114 Z₁ (dist_le_of_rare_residue_error p (j l) ∘ exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l))) (prime_power_residue_function ι (exists_rational_shift_diagonal g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (section_coordinate_bound ω ω' e) k.1) (congrFun (section_coordinate_bound ω ω' e) l)
  have ind : Indep Z₁ (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) :=
    (indep_residue_coordinate_family g l).mono (fun _ _ e => funext fun k => congrArg (dist_le_of_rare_residue_error p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : bou_100 Z₁ (prime_power_fiber_scaling_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g k))) :=
    (box_cone_and_is_closed_of_bounded_parameters Z₁).1.prime_power_fiber_scaling_finset_sum fun k hk => (S.residue_error_compatibility hγ (hj k) (eventually_norm_sub_fderiv_le_second_variable k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.successive_stage_sum_identity hγ hj' l).1, Function.update_self,
    finset_sum_character_congr_1 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], filtration_map_eq_of_mutual_observability toPair twist_by_torsion,
    filtration_map_independent_sum (Z := dist_le_of_rare_residue_error p (j l) ∘ exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) ind (fun _ _ e => congrArg (dist_le_of_rare_residue_error p (j l)) e) preserved_under_nonneg_shift fix
      ((S.equivariant_filtration_of_le hγ hl').eqv.exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable l)),
    S.filtration_map_succ_eq hγ hl' (eventually_norm_sub_fderiv_le_second_variable l), split]

private theorem irreducibility_pairing_antitone (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : bou_100 (prime_power_residue_function ι N) u) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N') u ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u := by
  refine rational_shift_diagonal_induction h le (P := fun B => matrix_family_bilinear_form (S.irreducibility_scalar γ ι B) u ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.eval_rational_shift hγ hj, S.eval_rational_shift hγ hj', ← S.restrict_sum_norm_succ hγ hj hl]
  exact (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 _).2.2.1 u (hu.mono (residue_observable_mono hN))

private theorem pairing_of_le_fg (h : N'.FG) (le : N ≤ N') :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.prime_profile_mem_and_norm_sq (ι := ι) hγ (fg_of_le_1 h le)
  refine le_antisymm ?_ (S.bilinear_form_irreducibility_scalars hγ h le)
  rw [matrix_family_pairing_comm, ← norm, ← pairing_self_eq_norm_sq]
  exact S.irreducibility_pairing_antitone hγ h le fix

theorem restrict_irreducible (h : N'.FG) (le : N ≤ N') : filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N') = S.irreducibility_scalar γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.prime_profile_mem_and_norm_sq (ι := ι) hγ (fg_of_le_1 h le)
  obtain ⟨mem, self, -, -, mab_100⟩ := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (prime_power_residue_function ι N)).1 (box_cone_and_is_closed_of_bounded_parameters _).2 (S.irreducibility_scalar γ ι N')
  have close := mab_100 _ fix
  have up := S.irreducibility_pairing_antitone hγ h le mem
  have dist_eq := dist_sq_eq_symm_integral (S.irreducibility_scalar γ ι N) (filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N'))
  rw [matrix_family_pairing_comm, S.pairing_of_le_fg hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [filtration_level_condition_bounded_filtration_map] at dist_eq ⊢
  linarith

private theorem irreducible_pairing_le (h : N.FG) (h' : N'.FG) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') ≤ pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ := by
  have pr : filtration_level_condition_bounded_filtration_map (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N') = S.irreducibility_scalar γ ι (N ⊓ N') := by
    rw [adjoint_commutator_estimate (prime_power_inf_measure h h') (residue_observable_mono inf_le_left) (S.prime_profile_mem_and_norm_sq hγ h').2.1, S.restrict_irreducible hγ h' inf_le_right]
  rw [← S.pairing_of_le_fg (ι := ι) hγ h inf_le_left, ← pr, matrix_family_pairing_comm]
  exact (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 _).2.2.1 _ (S.prime_profile_mem_and_norm_sq hγ h).2.1

private theorem irreducibility_scalar_sup_inf (h : N.FG) (h' : N'.FG) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ ∧
    S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N' = S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (pri_101 p γ γ * ·) (sup_inf_bound_eq_sum h h')
  have left := norm_add_sq_1 (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N')
  have right := norm_add_sq_1 (S.irreducibility_scalar γ ι (N ⊔ N')) (S.irreducibility_scalar γ ι (N ⊓ N'))
  rw [(S.prime_profile_mem_and_norm_sq hγ h).2.2, (S.prime_profile_mem_and_norm_sq hγ h').2.2] at left
  rw [(S.prime_profile_mem_and_norm_sq hγ hs).2.2, (S.prime_profile_mem_and_norm_sq hγ (fg_of_le_1 h inf_le_left)).2.2, matrix_family_pairing_comm,
    S.pairing_of_le_fg hγ hs inf_le_sup] at right
  have prod := pairing_box_add_of_opposite (S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N')) (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N')
  have h_loc_9278 := pairing_box_add_of_opposite (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι (N ⊔ N')) (S.irreducibility_scalar γ ι (N ⊓ N'))
  have h_loc_17182 := pairing_box_add_of_opposite (S.irreducibility_scalar γ ι N') (S.irreducibility_scalar γ ι (N ⊔ N')) (S.irreducibility_scalar γ ι (N ⊓ N'))
  rw [S.pairing_of_le_fg hγ hs le_sup_left, matrix_family_pairing_comm, S.pairing_of_le_fg hγ h inf_le_left, matrix_family_pairing_comm] at h_loc_9278
  rw [S.pairing_of_le_fg hγ hs le_sup_right, matrix_family_pairing_comm, S.pairing_of_le_fg hγ h' inf_le_right, matrix_family_pairing_comm] at h_loc_17182
  have le := S.irreducible_pairing_le (ι := ι) hγ h h'
  have dist_eq := dist_sq_eq_symm_integral (S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N')) (S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N')
  have nonneg := sq_nonneg (dist (S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N')) (S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem pairing_scalars_eq_weight_inf (h : N.FG) (h' : N'.FG) : matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') = pri_101 p γ γ * weighted_pair_bound (N ⊓ N') ⊥ :=
  (S.irreducibility_scalar_sup_inf hγ h h').1
theorem scalar_join_meet_identity (h : N.FG) (h' : N'.FG) :
    S.irreducibility_scalar γ ι N ⊞₂ S.irreducibility_scalar γ ι N' = S.irreducibility_scalar γ ι (N ⊔ N') ⊞₂ S.irreducibility_scalar γ ι (N ⊓ N') :=
  (S.irreducibility_scalar_sup_inf hγ h h').2

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
