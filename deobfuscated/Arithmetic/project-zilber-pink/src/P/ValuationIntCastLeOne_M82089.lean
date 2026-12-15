import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open Polynomial

section h_arg_6615
variable {K : Type} [Field K] (v : Val K)

theorem valuation_nat_cast_le_one_1 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ih (by simp))

theorem valuation_int_cast_le_one_5 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using valuation_nat_cast_le_one_1 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast valuation_nat_cast_le_one_1 v (k + 1)

theorem valuation_factorial_le_int {N : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : m.natAbs ≤ N) : v.ν (N.factorial : K) ≤ v.ν (m : K) := by
  have d : m ∣ (N.factorial : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 h0) h1))
  obtain ⟨k, hk⟩ := d
  have : (N.factorial : K) = (m : K) * (k : K) := by exact_mod_cast congrArg (Int.cast : ℤ → K) hk
  rw [this, map_mul]
  exact (mul_le_mul_of_nonneg_left (valuation_int_cast_le_one_5 v k) (v.ν.nonneg _)).trans (mul_one _).le

variable {n : ℕ} (L : IntegralLieBracket n)

theorem valuation_killing_det_le_one : v.ν (scaled_mul_mem_filtration L K).det ≤ 1 := by
  have e : (scaled_mul_mem_filtration L K).det = (((scaled_mul_mem_filtration L ℤ).det : ℤ) : K) := (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  rw [e]; exact valuation_int_cast_le_one_5 v _

theorem valuation_lower_bound_of_relation {c : ℕ} {b : ℝ} (ok : AffineRelationSystem L v c b) : 1 ≤ b ∧ ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * c → 1 ≤ b * v.ν (m : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := valuation_killing_det_le_one v L
  have f := valuation_nat_cast_le_one_1 v (2 * c).factorial
  have a0 := v.ν.nonneg (scaled_mul_mem_filtration L K).det
  have pair_eq_code_of_equality := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg pair_eq_code_of_equality a0]
  refine ⟨?_, fun m h0 hm => ?_⟩
  · nlinarith [mul_le_one₀ f a0 a]
  · have := valuation_factorial_le_int v h0 hm
    nlinarith [mul_le_mul_of_nonneg_right this a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (m : K))]

theorem separating_coordinates_ad {r : ℝ} {x : complex_coordinate_condition n K} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (hx : Ari_100 v r x) : SeparatingLevelCoordinates v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact log_sum_le_weighted_fibre_sum _ tendsto_inv_pow_at_top_zero fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (valuation_int_cast_le_one_5 v _) (v.ν.nonneg _) tendsto_inv_pow_at_top_zero).trans (mul_one r).le


theorem separating_level_sub {r : ℝ} {A B : transform_compatible n K} (a : SeparatingLevelCoordinates v r A) (b : SeparatingLevelCoordinates v r B) : SeparatingLevelCoordinates v r (A - B) := fun p q => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (a p q) (by rw [AbsoluteValue.map_neg]; exact b p q))

variable [CharZero K]

theorem separating_bound_lagrange_factor {b : ℝ} (evr_100 : 1 ≤ b) {A : transform_compatible n K} (hA : SeparatingLevelCoordinates v b A) {i j : ℤ}
    (hinv : 1 ≤ b * v.ν (((i - j : ℤ)) : K)) :
    SeparatingLevelCoordinates v (b * b) (aeval A (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))) := by
  have exi_122 : (0 : ℝ) ≤ b := by linarith
  have hp : 0 < v.ν (((i - j : ℤ)) : K) := by
    by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg (((i - j : ℤ)) : K)]
  rw [map_mul, map_sub, aeval_C, aeval_C, aeval_X]
  refine SeparatingLevelCoordinates.mul ?_ (separating_level_sub v hA ?_) exi_122 exi_122
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_inv₀, map_intCast, map_inv₀]
      calc (v.ν (((i - j : ℤ)) : K))⁻¹ = (v.ν (((i - j : ℤ)) : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν (((i - j : ℤ)) : K))⁻¹ * (b * v.ν (((i - j : ℤ)) : K)) :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    · simp; exact exi_122
  · intro p q
    rw [algebraMap_matrix_apply]
    split_ifs
    · rw [map_intCast]; exact (valuation_int_cast_le_one_5 v j).trans evr_100
    · simp; exact exi_122

theorem separating_bound_aeval_prod {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (A : transform_compatible n K) (s : Finset ℤ) (f : ℤ → ℚ[X])
    (h : ∀ j ∈ s, SeparatingLevelCoordinates v r (aeval A (f j))) : SeparatingLevelCoordinates v (r ^ s.card) (aeval A (∏ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (separating_identity : SeparatingLevelCoordinates v 1 (1 : transform_compatible n K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) tendsto_inv_pow_at_top_zero (pow_nonneg tendsto_inv_pow_at_top_zero _)

theorem rat_aeval_mul_vec_of_eigenvector_1 {A : transform_compatible n K} {μ : K} {y : complex_coordinate_condition n K} (hy : A *ᵥ y = μ • y) (p : ℚ[X]) :
    aeval A p *ᵥ y = aeval μ p • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A) (C a * X ^ k) X, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih,
      map_mul (aeval μ) (C a * X ^ k) X, aeval_X, smul_smul, mul_comm]

def integer_set_polynomial (I T : Finset ℤ) : ℚ[X] := ∑ i ∈ T, ∏ j ∈ I.erase i, (C ((((i - j : ℤ) : ℚ))⁻¹) * (X - C (((j : ℤ) : ℚ))))

theorem aeval_indicator_polynomial (I T : Finset ℤ) (hT : T ⊆ I) {i : ℤ} (hi : i ∈ I) :
    aeval ((i : ℤ) : K) (integer_set_polynomial I T) = if i ∈ T then 1 else 0 := by
  classical
  simp only [integer_set_polynomial, map_sum, map_prod, map_mul, map_sub, aeval_C, aeval_X, map_inv₀, map_intCast]
  split_ifs with h_mem_2404
  · rw [Finset.sum_eq_single i]
    · refine Finset.prod_eq_one fun j hj => ?_
      have hj' : j ≠ i := (Finset.mem_erase.1 hj).1
      have : ((i - j : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hj'))
      rw [← Int.cast_sub]; exact inv_mul_cancel₀ this
    · intro b _ hb
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb, hi⟩) (by simp)
    · intro h; exact absurd h_mem_2404 h
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hb' : b ≠ i := fun e => h_mem_2404 (e ▸ hb)
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hb', hi⟩) (by simp)

theorem eq_zero_of_weight_outside_interval {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) {i : ℤ} (hi : i ∉ Set.Icc (-(c : ℤ)) c) {y : complex_coordinate_condition n K}
    (hy : y ∈ wt L h i) : y = 0 := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L K h).mulVecLin
  have d := ind.disjoint_biSup (x := (i : K)) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hi (Int.cast_injective e ▸ hj))
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K h).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  have : y ∈ (⊥ : Submodule K (complex_coordinate_condition n K)) := d ▸ hy
  simpa using this

end h_arg_6615

theorem number_field_extension_condition_holds_7 : exists_adjoint_weight_projector := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨evr_100, hinv⟩ := valuation_lower_bound_of_relation v L ok
  have exi_122 : (0 : ℝ) ≤ b := by linarith
  have hA : SeparatingLevelCoordinates v b (ad L K h) := separating_coordinates_ad v L exi_122 hb
  refine ⟨aeval (ad L K h) (integer_set_polynomial (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [integer_set_polynomial, map_sum]
    refine Finset.sum_induction _ (SeparatingLevelCoordinates v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg exi_122])
      fun i hi => ?_
    have h_loc_22587 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_loc_22587, Int.card_Icc]; omega
    have := separating_bound_aeval_prod v (mul_nonneg exi_122 exi_122) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_le_1637 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_loc_4385 := Finset.mem_Icc.1 h_loc_22587
      exact separating_bound_lagrange_factor v evr_100 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [rat_aeval_mul_vec_of_eigenvector_1 hy', aeval_indicator_polynomial _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := eq_zero_of_weight_outside_interval L hz (by simpa using hI) hy
      subst this; simp

end finite_scale_index.finitary_prime_condition
