module
public import P.UniformTestBounds_M33961
public import P.MultiplierEqMinorCriterion_M90576
public import P.MulEqSumSupportProduct_M92882

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegerSetLimit
open weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

structure GradedFlagCompatibility (G : SquareSummableGrading M) (P : ℤ → M.Sub Unit) (u w : M.toint_102.admissible_endomorphisms) : Prop where
  anti : Antitone P
  submodule_le_of_prime_scale : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  block_eq_zero_of_lt : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def valuation_coeff_le_of_vandermonde (G : SquareSummableGrading M) (u : M.toint_102.admissible_endomorphisms) (n : ℕ) : M.toint_102.admissible_endomorphisms :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.fif_100 (integer_indexed_coefficients K (-1) 0 p.1) * u * G.fif_100 (integer_indexed_coefficients K 1 0 p.2)

variable {G : SquareSummableGrading M} {P : ℤ → M.Sub Unit} {u w : M.toint_102.admissible_endomorphisms}

theorem projected_vandermonde_operator_eq_choose_smul (n : ℕ) (a b : ℤ) :
    G.π a * valuation_coeff_le_of_vandermonde G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have wed_100 : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [valuation_coeff_le_of_vandermonde, Finset.mul_sum, Finset.sum_mul, projection_sandwich_eq_smul, wed_100, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [integer_indexed_coefficients]

namespace GradedFlagCompatibility
variable (h : GradedFlagCompatibility G P u w)
include h

theorem graded_block_eq_zero (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * valuation_coeff_le_of_vandermonde G u n * G.π b = 0 := by
  rw [projected_vandermonde_operator_eq_choose_smul]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem coeff_map_le_shifted_step (n : ℕ) (j : ℤ) : (G.finrank_le_sum_local_contributions j).transform_submodule (w * valuation_coeff_le_of_vandermonde G u n) ≤ G.finrank_le_sum_local_contributions (j - n) := by
  rw [int_102.Sub.transform_submodule_mul, ← int_102.Sub.transform_submodule_one (G.finrank_le_sum_local_contributions (j - n)), ← h.inv_mul, int_102.Sub.transform_submodule_mul, h.flag]
  refine int_102.Sub.transform_submodule_mono w (int_102.Sub.transform_sum_le fun p hp => ?_)
  calc _ = (((G.finrank_le_sum_local_contributions j).transform_submodule (G.fif_100 (integer_indexed_coefficients K 1 0 p.2))).transform_submodule u).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 p.1)) := by
          simp only [int_102.Sub.transform_submodule_mul]
    _ ≤ (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 p.1)) :=
          h.flag j ▸ int_102.Sub.transform_submodule_mono _ (int_102.Sub.transform_submodule_mono _ (stab_of_step G _ j))
    _ ≤ P (j - p.1) := h.submodule_le_of_prime_scale _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem projection_coeff_mul_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * valuation_coeff_le_of_vandermonde G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine projection_mul_eq_zero_of_lt G ?_ hlt
    rw [im_real_matrix_mul]
    exact (int_102.Sub.transform_submodule_mono _ (G.restrict_representation_le le_rfl)).trans (h.coeff_map_le_shifted_step n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine product_eq_zero G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.block_eq_zero_of_lt a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.graded_block_eq_zero n (by omega), mul_zero]

private theorem projection_mul_eq_insert_projection {c : ℤ} {X : M.toint_102.admissible_endomorphisms} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  mul_eq_mul_projection_mul G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.block_eq_zero_of_lt c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem projection_mul_weight_mul_projection (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.projection_mul_eq_insert_projection (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem mul_eq_sum_over_support (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * valuation_coeff_le_of_vandermonde G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.projection_mul_eq_insert_projection (X := valuation_coeff_le_of_vandermonde G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.graded_block_eq_zero n (by omega)],
      h.projection_mul_weight_mul_projection, ← mul_assoc, projected_vandermonde_operator_eq_choose_smul, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * valuation_coeff_le_of_vandermonde G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * valuation_coeff_le_of_vandermonde G u n * G.π b := by
        rw [← mul_eq_mul_projection_mul G (b - n) fun d hd => by rw [mul_assoc, h.projection_coeff_mul_eq_zero n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, projected_vandermonde_operator_eq_choose_smul]

theorem exists_period_endomorphism (α : K) : ∃ f : M.toint_102.admissible_endomorphisms,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.ske_100 a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.ske_100 a b hab.ne', h.up a b hab]
  · refine ⟨G.fif_100 (fun i => α ^ (-i)) * u * G.fif_100 (fun i => α ^ i), fun a b => ?_⟩
    rw [projection_sandwich_eq_smul]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem map_add_eq_mul_1 {f : K → M.toint_102.admissible_endomorphisms}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have eval_sum_elim_eq_algebra_map_mul : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [eval_sum_elim_eq_algebra_map_mul]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine eq_of_projection_mul_eq G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact product_eq_zero G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := mul_eq_sum_support_product G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.mul_eq_sum_over_support (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [eval_sum_elim_eq_algebra_map_mul, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end GradedFlagCompatibility

structure GradedOperatorExpansion (G : SquareSummableGrading M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toint_102.admissible_endomorphisms) (u : K → M.toint_102.admissible_endomorphisms) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.finrank_le_sum_local_contributions i).transform_submodule (u 1) = P i
  trace_span_of_paired_scalars : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, finite_lattice_configuration (P i) (G.weight_lt_of_boundary_bound i) T) → ∀ l, Stab (U l) T

theorem exists_residue_operator_lift (G : SquareSummableGrading M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.weight_lt_of_boundary_bound i))
    (k : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, GradedOperatorExpansion G P U u := by
  obtain ⟨G', has_independent_restrictions, hlt⟩ := fraction_ring_product_criterion G anti c
  obtain ⟨u₀, hu⟩ := G.exi_105 G'.π
  obtain ⟨w₀, hw⟩ := G'.exi_105 G.π
  have h : GradedFlagCompatibility G P u₀ w₀ :=
    { anti, submodule_le_of_prime_scale := k
      flag := fun i => (transform_rank_step hlt hu i).trans (has_independent_restrictions i)
      mul_inv := mul_eq_one_of_support (fun i => (hlt i).symm) hw hu
      inv_mul := mul_eq_one_of_support hlt hu hw
      up := fun _ _ hab => projection_mul_projection_eq_zero hlt hu hab
      block_eq_zero_of_lt := fun _ _ hab => projection_comparison_eq_zero hlt hw hab
      diag := projection_diagonal_eq_self hlt hu }
  choose U hU using fun l : ℕ => G.exi_105 fun j => G.π (j - l) * u₀
  choose f hf using h.exists_period_endomorphism
  refine ⟨U, f, G.ext_of_mul_proj_eq fun i => by simp [hU, h.diag],
    fun i l => G.ext_of_mul_proj_eq fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.map_add_eq_mul_1 hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.graded_projection_mul]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.ske_100 _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from eq_of_projection_mul_eq G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.subspace_eq_sup_complementary_intersections T).2 fun i => by rw [has_independent_restrictions, hlt]; exact hS i
    refine G.stable_of_stable_blocks_1 fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end Ari_102.PrimeLocalAnalysis.IntegerSetLimit
