module

public import P.BoundedPowerSeriesSubring_M72769
public import P.PortPermutationBound_M75886
import P.AuxiliaryQuadraticBound_M34873
import P.EventuallyResidueBoundFive_M60069
import P.CardPointedDifferentialAlgebra_M42591
import P.ContDiffClmApplyOfContDiff_M69753

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop}

lemma orbit_approximation.exists_root_reflection_matrix : orbit_approximation hyp D D 0 1 1 := orbit_approximation_iff_eq.2 fun c => ⟨c + 1, 0, finite_pair_substitution_estimate.exists_root_reflection_matrix c⟩

lemma orbit_approximation.trans {e e' l l' w w'} (h : orbit_approximation hyp D D' e l w) (h' : orbit_approximation hyp D' D'' e' l' w') (hlo_200 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : orbit_approximation hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine orbit_approximation_iff_eq.2 fun c => ?_
  obtain ⟨a, f, first⟩ := orbit_approximation_iff_eq.1 h c
  obtain ⟨b, g, second⟩ := orbit_approximation_iff_eq.1 h' a
  obtain ⟨m, t, hc⟩ := exists_load_bounds hlo_200 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc hlo_200 hw0.le hw⟩

theorem orbit_approximation_replicated_family (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : orbit_approximation hyp D (Σ _ : D, Fin r) 0 2 1 :=
  orbit_approximation_iff_eq.2 fun c => (exists_replicated_family_estimate D hr c).imp fun t h => ⟨0, h⟩

theorem exists_bounded_metric_extension (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    orbit_approximation hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := exists_bounded_finite_model hh D hD
  exact ⟨bounded_power_series_subring D (Fin σ), inferInstance, pos, size, orbit_approximation_iff_eq.2 move⟩

theorem permutation_action_transfer (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ modular_matrix_space k) {f₁ : G₁ → Equiv.Perm (modular_matrix_space k)}
    {fl : G → Equiv.Perm (modular_matrix_space k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → finite_permutation_bound 𝓕 p j fl β ld)
    (hR : SubspaceDivisorData f₁ (card G) β (ld + 1) lam) : orbit_approximation hyp D (PointedDifferentialAlgebra G₁ G) 1 (192 * lam + 24) 1 :=
  orbit_approximation_iff_eq.2 (modular_permutation_embedding_bound D hk port hh hR)

lemma weighted_monomial_mem {e l w} (h : orbit_approximation hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, WeightFiltrationSplitting hyp D c f e := by
  obtain ⟨c, f, move⟩ := orbit_approximation_iff_eq.1 h 0
  obtain ⟨C, hC⟩ := move.weighted_monomial_mem hl hw
  exact ⟨C, f, hC⟩

private lemma exists_iterated_orbit_approximation (hh : ∀ 𝓕 p j, hyp 𝓕 p j → commutator_eq_pairing_smul 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      orbit_approximation hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using orbit_approximation.exists_root_reflection_matrix⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', valuation_condition_add_log, matrix_subspace_ratio_bound⟩ := exists_bounded_metric_extension hh D' pos
    refine ⟨D'', inferInstance, pos', valuation_condition_add_log.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans matrix_subspace_ratio_bound (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma twice_le_dyadic_bound {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have permutation_family_exists : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact ana_101 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul permutation_family_exists hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma exists_dyadic_embedding {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ modular_matrix_space k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have h_loc_10676 : card (Σ _ : D, Fin r) = card D * r := by simp
  have h_loc_25185 : card (modular_matrix_space k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [h_loc_10676]
    nlinarith
  · rw [Fintype.card_prod, h_loc_10676, h_loc_25185, Fintype.card_bool]
    linarith

theorem valuation_bound_near_unity (hC : exists_permutation_family) : valuation_growth_principle := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have mat_110 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG h_loc_16545 hβ h_diff_61 => ?_⟩
  obtain ⟨f₁, permutation_family_exists⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ h_diff_61
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have h_loc_17128 : card (PointedDifferentialAlgebra (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_pointed_differential_algebra, Fintype.card_fin]
    ring
  have h_lt_779 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := exists_iterated_orbit_approximation (hyp := fun 𝓕 p j => commutator_eq_pairing_smul 𝓕 p j ∧ finite_permutation_bound 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (PointedDifferentialAlgebra (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := exists_dyadic_embedding pos (twice_le_dyadic_bound (by norm_num) hk h_loc_16545 (h_loc_17128 ▸ size))
  have round := (stars.trans (orbit_approximation_replicated_family D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (permutation_action_transfer _ fill port (fun _ _ _ => And.right) permutation_family_exists) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := weighted_monomial_mem round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
