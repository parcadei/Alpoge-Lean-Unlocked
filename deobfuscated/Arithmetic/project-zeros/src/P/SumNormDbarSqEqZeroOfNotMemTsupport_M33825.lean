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
  unfold sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport
  rw [ResidueSubspaces.character_sum_reindex S (Z := fun l : Fin d' => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l)) (uniformization_of_basis_images g d') hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) (Fin.castLEEmb h)
    fun l hl => dite_eq_right fun hlt => hl ⟨⟨l, hlt⟩, Fin.ext rfl⟩]
  congr 1 with k
  simp [Fin.castLEEmb]

theorem coordinate_sum_action (hj : ∀ l, j l ≤ m + 1) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1)
    (h : homogeneous_gluing_base_change a i ≤ exists_rational_shift_diagonal g j) : i * pri_101 p γ γ ≤ matrix_family_bilinear_form (S.G γ (m + 1) i (exists_valuation_comparison_family ι a)) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) := by
  obtain ⟨combine_arithmetic_bounds, hout⟩ := (diagonal_membership_divisibility hj hi).1 h
  obtain ⟨e, he⟩ := (fg_iff_le_low (p := p)).1 (homogeneous_base_change_fg (g.1.symm a) (m + 1))
  have hb : g.1.symm a ∈ low p m (max d e) := Finsupp.supported_mono
    (Set.Iio_subset_Iio (le_max_right _ _))
    (he ((gluing_at_succ (g.1.symm a)).ge (Submodule.mem_span_singleton_self _)))
  have hA := uniformization_of_residue_condition (ι := ι) ha
  rw [ResidueSubspaces.valuation_comparison_product hb] at hA ⊢
  rw [S.coordinate_sum_extend_by_zero hγ hj (le_max_left d _)]
  refine ResidueSubspaces.profile_pairing_le S (uniformization_of_basis_images g _) hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) hi (fun l => ?_) hA
  by_cases hl : (l : ℕ) < d
  · simpa [hl] using combine_arithmetic_bounds ⟨l, hl⟩
  · simpa [hl] using hout l (not_lt.1 hl)

theorem prime_profile_pairing_bound (hj : ∀ l, j l ≤ m + 1) :
    isi_100 (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) ^ 2 = pri_101 p γ γ * weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ := by
  rw [← pairing_self_eq_norm_sq, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, ResidueSubspaces.prime_profile_pairing_sum_1 S (uniformization_of_basis_images g d) hγ hγ hj hj, weight_pairing_bot_eq_sum hj]
  simp

private theorem local_submodule_comparison {g' : fib_100 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : exists_rational_shift_diagonal g j ≤ exists_rational_shift_diagonal g' j') :
    pri_101 p γ γ * weighted_pair_bound (exists_rational_shift_diagonal g j) ⊥ ≤ matrix_family_bilinear_form (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j) (S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g' j') := by
  rw [weight_pairing_bot_eq_sum hj, Finset.mul_sum, matrix_family_pairing_comm, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_bilinear_form_le _ _ _)
  rw [matrix_family_pairing_comm, mul_comm]
  exact S.coordinate_sum_action hγ hj' (local_fraction_spec g l) (hj l) ((le_iSup _ l).trans le)

private theorem coordinate_sum_eq_of_reindex {g' : fib_100 p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : exists_rational_shift_diagonal g j = exists_rational_shift_diagonal g' j') : S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g' j' := by
  have h := S.local_submodule_comparison (ι := ι) hγ hj hj' e.le
  have n := S.prime_profile_pairing_bound (ι := ι) (g := g) hγ hj
  have n' := S.prime_profile_pairing_bound (ι := ι) (g := g') hγ hj'
  rw [← e] at n'
  unfold matrix_family_bilinear_form at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem eval_rational_shift (hj : ∀ l, j l ≤ m + 1) : S.irreducibility_scalar γ ι (exists_rational_shift_diagonal g j) = S.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport γ ι g j := by
  have ex : ∃ q : fib_100 p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ exists_rational_shift_diagonal g j = exists_rational_shift_diagonal q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  unfold irreducibility_scalar
  rw [dite_eq_left ex]
  exact S.coordinate_sum_eq_of_reindex hγ ex.choose_spec.1 hj ex.choose_spec.2.symm

theorem irreducibility_scalar_bot : S.irreducibility_scalar γ ι (⊥ : WeightedIrreducibilityBounds p m) = 0 := by
  have e : (⊥ : WeightedIrreducibilityBounds p m) = exists_rational_shift_diagonal (1 : fib_100 p m) (Fin.elim0 : Fin 0 → ℕ) := by simp [exists_rational_shift_diagonal]
  rw [e, S.eval_rational_shift hγ fun l => l.elim0, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  simp [prime_power_fiber_scaling_finset_sum]

theorem gluing_component_eq_comparison {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) :
    S.irreducibility_scalar γ ι (homogeneous_gluing_base_change a i) = S.G γ (m + 1) i (exists_valuation_comparison_family ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have e : homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) i = exists_rational_shift_diagonal g fun _ : Fin 1 => i := by simp [exists_rational_shift_diagonal]
  rw [e, S.eval_rational_shift hγ fun _ => hi, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  simp [prime_power_fiber_scaling_finset_sum, box_zero_eq_top]

theorem prime_profile_mem_and_norm_sq (h : N.FG) : mem_polar_cone_1 (S.irreducibility_scalar γ ι N) ∧ bou_100 (prime_power_residue_function ι N) (S.irreducibility_scalar γ ι N) ∧
    isi_100 (S.irreducibility_scalar γ ι N) ^ 2 = pri_101 p γ γ * weighted_pair_bound N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [S.eval_rational_shift hγ hj]
  refine ⟨(ResidueSubspaces.character_sum_parameter_bound S (uniformization_of_basis_images g d) hγ hj).1, ?_, S.prime_profile_pairing_bound hγ hj⟩
  refine bou_100.mono (fun r hr => ?_) (valuation_comparison_bound hj).2
  rw [sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, smul_finset_sum_character_1]
  congr 1
  funext l
  exact S.residue_error_compatibility hγ (hj l) (uniformization_of_residue_condition (local_fraction_spec g l)) r (funext fun ω => congrFun (congrFun hr ω) l)

theorem irreducibility_scalar_smul (h : N.FG) (g : fib_100 p m) : lie_representation_of_adjoint_generation _ ι g • S.irreducibility_scalar γ ι N = S.irreducibility_scalar γ ι (aeval_preserves_congruence g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [shift_diagonal_mul, S.eval_rational_shift hγ hj, S.eval_rational_shift hγ hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, smul_finset_sum_character_1]
  congr 1 with l
  rw [(S.equivariant_filtration_of_le hγ (hj l)).eqv _ _ (uniformization_of_residue_condition (local_fraction_spec g' l)), comparison_family_action]
  rfl

theorem bilinear_form_irreducibility_scalars (h : N'.FG) (le : N ≤ N') :
    pri_101 p γ γ * weighted_pair_bound N ⊥ ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ ι N') := by
  obtain ⟨g', d', j', hj', rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift (fg_of_le_1 h le)
  rw [S.eval_rational_shift hγ hj, S.eval_rational_shift hγ hj']
  exact S.local_submodule_comparison hγ hj hj' le

theorem irreducibility_pairing_low {γ' : ℝ → ℝ≥0} (hγ' : InseparableResidueComparison p γ') (le : N ≤ low p m d) :
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (S.irreducibility_scalar γ' ι (low p m d)) = pri_101 p γ γ' * weighted_pair_bound N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_weighted_local_family le
  rw [ResidueSubspaces.lower_space_eq_shifted_diagonal hg hg', S.eval_rational_shift hγ hj, S.eval_rational_shift hγ' fun _ => le_rfl, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport,
    ResidueSubspaces.prime_profile_pairing_sum_1 S (uniformization_of_basis_images g d) hγ hγ' hj fun _ => le_rfl, weight_pairing_bot_eq_sum hj]
  simp [hj]

theorem bilinear_form_nonneg_of_admissible (h : N.FG) {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := ResidueSubspaces.exists_bounded_diagonal_shift h
  rw [S.eval_rational_shift hγ hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, matrix_family_pairing_comm]
  refine (Finset.sum_nonneg fun l _ => ?_).trans (sum_bilinear_form_le _ _ _)
  rw [matrix_family_pairing_comm]
  exact bilinear_form_nonneg_of_equivariant (S.equivariant_filtration_of_le hγ (hj l)) (S.g_mono_of_inseparable_residue_comparison hγ hγ le_rfl le_rfl (hj l))
    (uniformization_of_residue_condition (local_fraction_spec g l)) hu

theorem irreducible_weight_eq (h : N ≤ low p m d) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d))) (S.irreducibility_scalar γ ι N) = prime_profile_value p γ * weighted_pair_bound N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := exists_weighted_local_family h
  obtain ⟨f, f'⟩ := ResidueSubspaces.valuation_comparison_of_generated_algebra (ι := ι) hg hg'
  rw [valuation_matrix_eq_of_same_fibers f f', S.eval_rational_shift hγ hj, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport,
    ResidueSubspaces.profile_sum_value S (uniformization_of_basis_images g d) hγ hj, weight_pairing_bot_eq_sum hj]

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
