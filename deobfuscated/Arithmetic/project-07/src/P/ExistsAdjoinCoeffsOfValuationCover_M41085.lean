module

public import P.UniformTestBounds_M33961
public import P.ExistsAnalyticInverseAdd_M70407

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem coeff_eq_zero_of_sum_smul_eq_zero [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure GradedShiftRelations (G : SquareSummableGrading M) (ε : ℤ) (U : ℕ → M.toint_102.admissible_endomorphisms) (u : K → M.toint_102.admissible_endomorphisms) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  eval_sum_elim_eq_algebra_map_mul : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem GradedOperatorFamilies.graded_shift_relations_of_family (S : GradedOperatorFamilies M) : GradedShiftRelations S.toSquareSummableGrading 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.nat_degree_le_of_embedding]
  eval_sum_elim_eq_algebra_map_mul α i l := by rw [one_mul, S.proj_mul_u_mul_proj]
  off α i j h := S.update_mem_of_im_gt α i j (by omega)
  add := S.map_add_eq_mul_2

theorem GradedOperatorFamilies.finite_cover_of_zero_mem (S : GradedOperatorFamilies M) : GradedShiftRelations S.toSquareSummableGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.value_zero_1
  deg i l := by simpa using S.projection_mul_eq_mul_projection (i + -1 * l) l
  eval_sum_elim_eq_algebra_map_mul α i l := by simpa using S.proj_mul_v_mul_proj α (i + -1 * l) l
  off α i j h := S.off_diagonal_vanishes α i j (by omega)
  add := S.map_add_1

namespace GradedShiftRelations
variable {G : SquareSummableGrading M} {ε : ℤ} {U : ℕ → M.toint_102.admissible_endomorphisms} {u : K → M.toint_102.admissible_endomorphisms} (h : GradedShiftRelations G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | has_independent_restrictions
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg has_independent_restrictions]
    rcases h.sign with rfl | rfl <;> ring

theorem exists_rational_shift_diagonal (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.eval_sum_elim_eq_algebra_map_mul α i 0

theorem mul_bad_place_weight_le_height : u 0 = 1 := by
  refine G.eq_of_projection_mul_eq fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.ske_100 i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.exists_rational_shift_diagonal, G.idem]
    · rw [h.eval_sum_elim_eq_algebra_map_mul, zero_pow l.succ_ne_zero, zero_smul, G.ske_100]
      rcases h.sign with rfl | rfl <;> omega

def exists_adjoin_coeffs_of_valuation_cover (α : K) : M.toint_102.admissible_endomorphismsˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.mul_bad_place_weight_le_height]
  inv_val := by rw [← h.add, neg_add_cancel, h.mul_bad_place_weight_le_height]

theorem is_unit_of_adic_congruence (α β : K) : h.exists_adjoin_coeffs_of_valuation_cover (α + β) = h.exists_adjoin_coeffs_of_valuation_cover α * h.exists_adjoin_coeffs_of_valuation_cover β := Units.ext (h.add α β)

theorem coordinate_at_zero_eq_one : h.exists_adjoin_coeffs_of_valuation_cover 0 = 1 := Units.ext h.mul_bad_place_weight_le_height

theorem coordinate_neg_eq_inv (α : K) : h.exists_adjoin_coeffs_of_valuation_cover (-α) = (h.exists_adjoin_coeffs_of_valuation_cover α)⁻¹ := Units.ext rfl

theorem torus_intertwines_scaling {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.fif_100 τ * u (α * t) = u α * G.fif_100 τ := by
  refine G.eq_of_projection_mul_eq fun i j => ?_
  rw [G.diagonal_mul_block_left, G.diagonal_mul_block_right]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.eval_sum_elim_eq_algebra_map_mul, h.eval_sum_elim_eq_algebra_map_mul, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem trace_span_of_paired_scalars {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stable_of_stable_blocks (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.exists_bounded_local_ideal_expansion T
  · rw [h.eval_sum_elim_eq_algebra_map_mul]
    exact ((hU l).mul (hπ _)).smul _

theorem block_diagonal_mul_2 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mul_eq_sum_support_product ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.eval_sum_elim_eq_algebra_map_mul, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.eval_sum_elim_eq_algebra_map_mul, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.ext_of_mul_proj_eq fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := coeff_eq_zero_of_sum_smul_eq_zero (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.block_diagonal_mul_2 α 1 i (l + m)
    rw [← h.add, h.eval_sum_elim_eq_algebra_map_mul, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem iSup_transform_eq_iSup_restrict (s : Set ℤ) :
    ⨆ i, ((G.one_le_valuation_of_integral_ratios s).transform_submodule (u 1)).transform_submodule (G.π i) = ⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l) := by
  simp only [← Sub.transform_submodule_mul]
  simp only [G.transform_eq_sup_projected_images]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, zero_image_eq_bot]
      exact bot_le
    · rw [h.eval_sum_elim_eq_algebra_map_mul]
      exact (lie_restriction_smul_le _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => res_100 (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.eval_sum_elim_eq_algebra_map_mul, one_pow, one_smul]

theorem orbit_sup_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, res_100 (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => res_100 (U m * G.π l)) m)
  simp only [Stab, Fin_101.transform_i_sup, ← im_real_matrix_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.graded_projection_mul]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, zero_image_eq_bot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (lie_restriction_smul_le _ _).trans (le l hl _)
end GradedShiftRelations
end Ari_102.PrimeLocalAnalysis
