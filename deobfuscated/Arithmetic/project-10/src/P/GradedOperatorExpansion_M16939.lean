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
  rw [valuation_coeff_le_of_vandermonde, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [projection_sandwich_eq_smul, integer_indexed_coefficients, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace GradedFlagCompatibility
variable (h : GradedFlagCompatibility G P u w)
include h

theorem graded_block_eq_zero (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * valuation_coeff_le_of_vandermonde G u n * G.π b = 0 := by
  rw [projected_vandermonde_operator_eq_choose_smul]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem coeff_map_le_shifted_step (n : ℕ) (j : ℤ) : (G.finrank_le_sum_local_contributions j).transform_submodule (w * valuation_coeff_le_of_vandermonde G u n) ≤ G.finrank_le_sum_local_contributions (j - n) := by
  have le : (G.finrank_le_sum_local_contributions j).transform_submodule (valuation_coeff_le_of_vandermonde G u n) ≤ P (j - n) := int_102.Sub.transform_sum_le fun p hp => by
    rw [int_102.Sub.transform_submodule_mul, int_102.Sub.transform_submodule_mul]
    refine (int_102.Sub.transform_submodule_mono _ ((int_102.Sub.transform_submodule_mono _ (stab_of_step G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.submodule_le_of_prime_scale p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [int_102.Sub.transform_submodule_mul]
  refine (int_102.Sub.transform_submodule_mono w le).trans ?_
  rw [← h.flag, ← int_102.Sub.transform_submodule_mul, h.inv_mul, int_102.Sub.transform_submodule_one]

theorem projection_coeff_mul_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * valuation_coeff_le_of_vandermonde G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine projection_mul_eq_zero_of_lt G ?_ hab
    rw [im_real_matrix_mul]
    exact (int_102.Sub.transform_submodule_mono _ (G.restrict_representation_le le_rfl)).trans (h.coeff_map_le_shifted_step n b)
  · rw [mul_assoc, ← mul_assoc]
    refine product_eq_zero G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.block_eq_zero_of_lt a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.graded_block_eq_zero n (hab.trans_le hd), mul_zero]

theorem mul_eq_sum_over_support (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have eval_inclusion_eq_comp_map : ∀ c, G.π c * valuation_coeff_le_of_vandermonde G u n * G.π b = G.π c * u * G.π (b - n) * (w * valuation_coeff_le_of_vandermonde G u n * G.π b) := fun c => by
    rw [← mul_eq_mul_projection_mul G (b - n) fun d hd => by rw [mul_assoc, h.projection_coeff_mul_eq_zero n hd, mul_zero]]
    calc G.π c * valuation_coeff_le_of_vandermonde G u n * G.π b = G.π c * (u * w) * valuation_coeff_le_of_vandermonde G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := eval_inclusion_eq_comp_map (b - n)
  rw [h.diag, projected_vandermonde_operator_eq_choose_smul, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← projected_vandermonde_operator_eq_choose_smul, eval_inclusion_eq_comp_map, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem exists_period_endomorphism (α : K) : ∃ f : M.toint_102.admissible_endomorphisms,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.ske_100 a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.ske_100 a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.fif_100 (fun i => α ^ (-i)) * u * G.fif_100 fun i => α ^ i, fun a b => ?_⟩
    rw [projection_sandwich_eq_smul]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem map_add_eq_mul_1 {f : K → M.toint_102.admissible_endomorphisms}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine eq_of_projection_mul_eq G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, product_eq_zero G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [mul_eq_sum_support_product G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.mul_eq_sum_over_support n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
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
  obtain ⟨G', ge, lt⟩ := fraction_ring_product_criterion G anti c
  obtain ⟨u, hu⟩ := G.exi_105 G'.π
  obtain ⟨w, hw⟩ := G'.exi_105 G.π
  have h : GradedFlagCompatibility G P u w := ⟨anti, k, fun i => (transform_rank_step lt hu i).trans (ge i),
    mul_eq_one_of_support (fun i => (lt i).symm) hw hu, mul_eq_one_of_support lt hu hw, fun _ _ => projection_mul_projection_eq_zero lt hu,
    fun _ _ => projection_comparison_eq_zero lt hw, projection_diagonal_eq_self lt hu⟩
  choose f hf using h.exists_period_endomorphism
  choose U hU using fun l : ℕ => G.exi_105 fun j => G.π (j - l) * u
  refine ⟨U, f, G.ext_of_mul_proj_eq fun j => ?_, fun i l => G.ext_of_mul_proj_eq fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.map_add_eq_mul_1 hf, fun i => ?_, fun T hT hP l => G.stable_of_stable_blocks_1 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.ske_100 _ _ hj, G.ske_100 i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, eq_of_projection_mul_eq G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.subspace_eq_sup_complementary_intersections T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end Ari_102.PrimeLocalAnalysis.IntegerSetLimit
