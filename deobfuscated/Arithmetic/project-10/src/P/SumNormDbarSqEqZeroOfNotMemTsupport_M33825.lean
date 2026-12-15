module
public import P.PrimePowerMulCircuit_M37994
public import P.ExistsValuationComparisonFamily_M93186
import P.ExistsLipschitzRemainder_M15305
import P.LowerSpaceEqShiftedDiagonal_M38313

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}
namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport (g : fib_100 p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l))

open Classical in
def irreducibility_scalar (N : WeightedIrreducibilityBounds p m) : W.M.F :=
  if h : ∃ q : fib_100 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = exists_rational_shift_diagonal q.1 q.2.2 then
    S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : InseparableResidueComparison p γ) {g : fib_100 p m} {d : ℕ} {j : Fin d → ℕ} {N N' : WeightedIrreducibilityBounds p m}
include hγ

private theorem coordinate_sum_extend_by_zero (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((ResidueSubspaces.character_sum_reindex S (uniformization_of_basis_images g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (finset_sum_character_congr_1 fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem coordinate_sum_action (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : homogeneous_gluing_base_change a i ≤ exists_rational_shift_diagonal g j) : i * pri_101 p γ γ ≤ matrix_family_bilinear_form (S.G γ (m + 1) i (exists_valuation_comparison_family ι a)) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := fg_iff_le_low.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := ResidueSubspaces.cone_condition_of_power_sum.2 fun l hl =>
    ResidueSubspaces.cone_condition_of_power_sum.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [shift_diagonal_extend (le_max_left d d₀)] at h
  rw [S.coordinate_sum_extend_by_zero hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have eventually_norm_sub_fderiv_le_second_variable := uniformization_of_residue_condition (ι := ι) ha
  rw [ResidueSubspaces.valuation_comparison_product low] at eventually_norm_sub_fderiv_le_second_variable ⊢
  exact ResidueSubspaces.profile_pairing_le S (uniformization_of_basis_images g _) hγ hj' hi ((diagonal_membership_divisibility hj' hi).1 h).1 eventually_norm_sub_fderiv_le_second_variable
theorem prime_profile_pairing_bound (hj : ∀ l, j l ≤ m + 1) : isi_100 (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) ^ 2 = pri_101 p γ γ * weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ := by
  rw [← pairing_self_eq_norm_sq, weight_pairing_bot_eq_sum hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, ResidueSubspaces.prime_profile_pairing_sum_1 S (uniformization_of_basis_images g d) hγ hγ hj hj]
  simp only [min_self]

private theorem local_submodule_comparison {g' : fib_100 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : exists_rational_shift_diagonal g j ≤ exists_rational_shift_diagonal g' j') :
    pri_101 p γ γ * weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ ≤ matrix_family_bilinear_form (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g' j') := by
  rw [matrix_family_pairing_comm, weight_pairing_bot_eq_sum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_bilinear_form_le _ _ _)
  rw [matrix_family_pairing_comm]
  exact S.coordinate_sum_action hγ hj' (local_fraction_spec g l) (hj l) ((le_iSup (fun l : Fin d => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l)) l).trans le)

private theorem coordinate_sum_eq_of_reindex {g' : fib_100 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : exists_rational_shift_diagonal g j = exists_rational_shift_diagonal g' j') : S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_eq_symm_integral, S.prime_profile_pairing_bound hγ hj, S.prime_profile_pairing_bound hγ hj', ← e]
  linarith [S.local_submodule_comparison (ι := ι) hγ hj hj' e.le]

theorem eval_rational_shift (hj : ∀ l, j l ≤ m + 1) : S.irreducibility_scalar γ ι (exists_rational_shift_diagonal g j) = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j := by
  have ex : ∃ q : fib_100 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ exists_rational_shift_diagonal g j = exists_rational_shift_diagonal q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [irreducibility_scalar, dite_eq_left ex]
  exact S.coordinate_sum_eq_of_reindex hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem irreducibility_scalar_bot : S.irreducibility_scalar γ ι (⊥ : WeightedIrreducibilityBounds p m) = 0 := by
  rw [show (⊥ : WeightedIrreducibilityBounds p m) = exists_rational_shift_diagonal 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.eval_rational_shift hγ fun l => l.elim0, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, Finset.univ_eq_empty, sum_character_empty]
theorem gluing_component_eq_comparison {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.irreducibility_scalar γ ι (homogeneous_gluing_base_change a i) = S.G γ (m + 1) i (exists_valuation_comparison_family ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) i = exists_rational_shift_diagonal g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i)).symm
  rw [line, S.eval_rational_shift hγ fun _ => hi, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, Finset.univ_unique, finset_sum_character_singleton]
  rfl
theorem prime_profile_mem_and_norm_sq (h : N.FG) : mem_polar_cone_1 (S.irreducibility_scalar γ ι N) ∧ bou_100 (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N) ∧
    isi_100 (S.irreducibility_scalar γ ι N) ^ 2 = pri_101 p γ γ * weighted_pair_bound N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [S.eval_rational_shift hγ hj]
  refine ⟨(ResidueSubspaces.character_sum_parameter_bound S (uniformization_of_basis_images g d) hγ hj).1, (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun l _ => ?_, S.prime_profile_pairing_bound hγ hj⟩
  exact (S.residue_error_compatibility hγ (hj l) (uniformization_of_residue_condition (local_fraction_spec g l))).mono fun ω ω' e =>
    congrFun ((valuation_comparison_bound hj).2 ω ω' e) l
theorem irreducibility_scalar_smul (h : N.FG) (g : fib_100 p m) : lie_representation_of_adjoint_generation _ ι g • S.irreducibility_scalar γ ι N = S.irreducibility_scalar γ ι (aeval_preserves_congruence g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [shift_diagonal_mul, S.eval_rational_shift hγ hj, S.eval_rational_shift hγ hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun l _ => ?_
  rw [(S.equivariant_filtration_of_le hγ (hj l)).eqv _ _ (uniformization_of_residue_condition (local_fraction_spec g' l)), comparison_family_action]
  rfl
theorem bilinear_form_irreducibility_scalars (h : N'.FG) (le : N ≤ N') : pri_101 p γ γ * weighted_pair_bound N ⊥ ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift (fg_of_le_1 h le)
  obtain ⟨g', d', j', hj', rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [S.eval_rational_shift hγ hj, S.eval_rational_shift hγ hj']
  exact S.local_submodule_comparison hγ hj hj' le
theorem irreducibility_pairing_low {γ' : ℝ → ℝ≥0} (hγ' : InseparableResidueComparison p γ') (le : N ≤ low p m d) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ' ι (low p m d)) = pri_101 p γ γ' * weighted_pair_bound N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_weighted_local_family le
  rw [ResidueSubspaces.lower_space_eq_shifted_diagonal hg hg', S.eval_rational_shift hγ hj, S.eval_rational_shift hγ' fun _ => le_rfl, weight_pairing_bot_eq_sum hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport,
    ResidueSubspaces.prime_profile_pairing_sum_1 S (uniformization_of_basis_images g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem bilinear_form_nonneg_of_admissible (h : N.FG) {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [S.eval_rational_shift hγ hj, matrix_family_pairing_comm]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (sum_bilinear_form_le _ _ _)
  rw [matrix_family_pairing_comm]
  exact bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ (hj l)) (S.g_mono_of_inseparable_residue_comparison hγ hγ le_rfl le_rfl (hj l)) (uniformization_of_residue_condition (local_fraction_spec g l)) hu
theorem irreducible_weight_eq (h : N ≤ low p m d) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d))) (S.irreducibility_scalar γ ι N) = prime_profile_value p γ * weighted_pair_bound N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_weighted_local_family h
  rw [S.eval_rational_shift hγ hj, weight_pairing_bot_eq_sum hj, valuation_matrix_eq_of_same_fibers (ResidueSubspaces.valuation_comparison_of_generated_algebra hg hg').1 (ResidueSubspaces.valuation_comparison_of_generated_algebra hg hg').2, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport,
    ResidueSubspaces.profile_sum_value S (uniformization_of_basis_images g d) hγ hj]

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
