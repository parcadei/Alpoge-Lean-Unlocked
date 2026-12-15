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
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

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
  deg i l := by simpa using S.nat_degree_le_of_embedding i l
  eval_sum_elim_eq_algebra_map_mul α i l := by simpa using S.proj_mul_u_mul_proj α i l
  off α i j hij := S.update_mem_of_im_gt α i j (by omega)
  add := S.map_add_eq_mul_2

theorem GradedOperatorFamilies.finite_cover_of_zero_mem (S : GradedOperatorFamilies M) : GradedShiftRelations S.toSquareSummableGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.value_zero_1
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.projection_mul_eq_mul_projection (i - l) l
  eval_sum_elim_eq_algebra_map_mul α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.proj_mul_v_mul_proj α (i - l) l
  off α i j hij := S.off_diagonal_vanishes α i j (by omega)
  add := S.map_add_1

namespace GradedShiftRelations
variable {G : SquareSummableGrading M} {ε : ℤ} {U : ℕ → M.toint_102.admissible_endomorphisms} {u : K → M.toint_102.admissible_endomorphisms} (h : GradedShiftRelations G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem epsilon_mul_self : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem ne_add_signed_length (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem exists_rational_shift_diagonal (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.eval_sum_elim_eq_algebra_map_mul α i 0

theorem mul_bad_place_weight_le_height : u 0 = 1 := G.eq_of_projection_mul_eq fun a b => by
  rw [mul_one, G.graded_projection_mul]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.eval_sum_elim_eq_algebra_map_mul 0 a 0
    · rw [h.eval_sum_elim_eq_algebra_map_mul, zero_pow hl.ne', zero_smul, ite_eq_right (h.ne_add_signed_length a hl)]

def exists_adjoin_coeffs_of_valuation_cover (α : K) : M.toint_102.admissible_endomorphismsˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.mul_bad_place_weight_le_height]
  inv_val := by rw [← h.add, neg_add_cancel, h.mul_bad_place_weight_le_height]

theorem is_unit_of_adic_congruence (α β : K) : h.exists_adjoin_coeffs_of_valuation_cover (α + β) = h.exists_adjoin_coeffs_of_valuation_cover α * h.exists_adjoin_coeffs_of_valuation_cover β := Units.ext (h.add α β)

theorem coordinate_at_zero_eq_one : h.exists_adjoin_coeffs_of_valuation_cover 0 = 1 := Units.ext h.mul_bad_place_weight_le_height

theorem coordinate_neg_eq_inv (α : K) : h.exists_adjoin_coeffs_of_valuation_cover (-α) = (h.exists_adjoin_coeffs_of_valuation_cover α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.is_unit_of_adic_congruence, neg_add_cancel, h.coordinate_at_zero_eq_one])

theorem torus_intertwines_scaling {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.fif_100 τ * u (α * t) = u α * G.fif_100 τ := G.eq_of_projection_mul_eq fun a b => by
  rw [G.diagonal_mul_block_left, G.diagonal_mul_block_right]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.eval_sum_elim_eq_algebra_map_mul, h.eval_sum_elim_eq_algebra_map_mul, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem trace_span_of_paired_scalars {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.stable_of_stable_blocks_1 fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.exists_bounded_local_ideal_expansion T
    · rw [h.eval_sum_elim_eq_algebra_map_mul]
      exact ((hU l).mul (hπ _)).smul _

theorem block_diagonal_mul_2 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.epsilon_mul_self, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.epsilon_mul_self
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.mul_eq_sum_support_product _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.eval_sum_elim_eq_algebra_map_mul β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.eval_sum_elim_eq_algebra_map_mul, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.ext_of_mul_proj_eq fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.block_diagonal_mul_2 α 1 i (l + m)
    rw [← h.add, h.eval_sum_elim_eq_algebra_map_mul, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := coeff_eq_zero_of_sum_smul_eq_zero hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem iSup_transform_eq_iSup_restrict (s : Set ℤ) :
    ⨆ i, ((G.one_le_valuation_of_integral_ratios s).transform_submodule (u 1)).transform_submodule (G.π i) = ⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l) := by
  simp only [G.transform_eq_sup_projected_images, Fin_101.transform_i_sup, ← im_real_matrix_mul, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with intermediate_valuation_condition_holds_2 | ⟨k, rfl⟩
    · rw [h.off 1 i _ intermediate_valuation_condition_holds_2, zero_image_eq_bot]
      exact bot_le
    · rw [h.eval_sum_elim_eq_algebra_map_mul, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.eval_sum_elim_eq_algebra_map_mul 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg res_100 this).ge)

theorem orbit_sup_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, res_100 (U m * G.π l)) := by
  simp only [Stab, Fin_101.transform_i_sup, ← im_real_matrix_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.graded_projection_mul]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, zero_image_eq_bot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (lie_restriction_smul_le _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end GradedShiftRelations
end Ari_102.PrimeLocalAnalysis
