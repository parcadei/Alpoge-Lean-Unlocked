module
public import P.SmoothFrameBounds_M51708

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate

open MvPolynomial w_arith.quadratic_field_conjugate_height_bound w_arith.V.EffectiveForm_1

namespace smooth_frame_bounds

theorem sum_abs_coeff_eq_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem sum_nat_abs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [sum_abs_coeff_eq_of_support_subset (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    sum_abs_coeff_eq_of_support_subset P (Finset.subset_union_left (s₂ := Q.support)),
    sum_abs_coeff_eq_of_support_subset Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem coeff_norm_sum_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem sum_nat_abs_coeff_variable {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem effective_form_bound_mono {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 s P) (hsg : s ≤ g) :
    Bounded_1 g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem frame_index_injective {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (smooth_coordinate_frame n T) := by
  intro b c h
  unfold smooth_coordinate_frame at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem frame_polynomial_degree_le_one {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (smooth_frame_polynomial n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [smooth_frame_polynomial]
  | succ j => simp [smooth_frame_polynomial, totalDegree_X]

theorem frame_coeff_sum_le_one {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (smooth_frame_polynomial n T a).support, ((smooth_frame_polynomial n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [smooth_frame_polynomial]
  | succ j => simp only [smooth_frame_polynomial, Fin.cases_succ]; rw [sum_nat_abs_coeff_variable]

theorem frame_coordinate_difference_bound {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    Bounded_1 g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + smooth_frame_polynomial n T p.2 : MvPolynomial (SmoothCoordinateFrame k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (frame_polynomial_degree_le_one n T p.2).trans (by omega)
  · have ten_101 : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (sum_nat_abs_coeff_add_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (sum_nat_abs_coeff_add_le _ _) _) ?_
    rw [coeff_norm_sum_neg, sum_nat_abs_coeff_variable, sum_nat_abs_coeff_variable]
    have := frame_coeff_sum_le_one n T p.2
    omega

theorem card_smooth_coordinate_frame_le (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (SmoothCoordinateFrame k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [SmoothCoordinateFrame, indexed_fiber, indexed_face_family, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end smooth_frame_bounds

open smooth_frame_bounds in
theorem finite_index_code : smooth_frame_bounds := by
  intro k n s g T E hE hsg hg
  refine ⟨card_smooth_coordinate_frame_le k n T, fun i => ?_⟩
  rcases i with b | p
  · exact bounded_rename_of_le (frame_index_injective n T) (effective_form_bound_mono (hE b.1) hsg)
  · exact frame_coordinate_difference_bound T p hg

end w_arith.quadratic_field_conjugate_height_bound.ExplicitInequalities_1.witt_homogeneous_certificate
