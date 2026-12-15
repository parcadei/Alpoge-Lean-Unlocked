module
public import P.InvariantSiegelFamily_M34407

public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvp_100 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun _ _ ha ↦ by simp [notMem_support_iff.mp ha]

private theorem polynomial_absolute_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvp_100 (P + Q) ≤ mvp_100 P + mvp_100 Q := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 support_add, absolute_size_eq_sum_of_support_subset_1 Finset.subset_union_left,
    absolute_size_eq_sum_of_support_subset_1 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_absolute_size_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvp_100 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvp_100 (f i) :=
  Finset.le_sum_of_subadditive mvp_100 (by simp [mvp_100]) polynomial_absolute_size_add_le s f

private theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    mvp_100 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [mvp_100, support_monomial, hc]

private theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) : mvp_100 (-P) = mvp_100 P := by
  simp [mvp_100]

private theorem coeff_norm_mul_variable {σ : Type} (P : MvPolynomial σ ℤ) (j : σ) :
    mvp_100 (P * X j) = mvp_100 P := by
  simp [mvp_100, Finset.sum_map]

private theorem polynomial_absolute_size_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : mvp_100 (rename f P) = mvp_100 P := by
  classical
  rw [mvp_100, support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simp [mvp_100, coeff_rename_mapDomain f hf]

private theorem pderiv_degree_and_size_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree ∧
      mvp_100 (pderiv i P) ≤ P.totalDegree * mvp_100 P := by
  have hP : pderiv i P = ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pderiv_monomial
  rw [hP]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_),
    (polynomial_absolute_size_sum_le _ _).trans ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree ha))
  · rw [mvp_100, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [sum_nat_abs_coeff_monomial_2, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem derivation_mv_polynomial_aeval {σ K : Type} [Fintype σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (v : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have h_loc_6107 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : σ → MvPolynomial σ ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    rw [h_loc_6107, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem intermediate_field_integrality_reduction : integral_extension_of_nonsingular_lift_data := by
  intro G G' hL hA hR hS E g D x hy hx
  obtain ⟨hτ, -, hlo_117⟩ := hy
  obtain ⟨P, hPb, hP0, hPx⟩ := hS E g x hx
  have h_le_7851 : mvp_100 P ≤ 2 ^ G g := hPb.2
  set N := G g
  set v : Option E.τ → E.K := fun o ↦ o.elim x E.y
  have hchain := derivation_mv_polynomial_aeval D v P
  rw [hP0, D.map_zero, Fintype.sum_option] at hchain
  have h_loc_21870 : v none = x := rfl
  have hvs : ∀ i, v (some i) = E.y i := fun _ ↦ rfl
  simp only [h_loc_21870, hvs] at hchain
  have h_loc_11898 : g ≤ N := (lt_prime_power_window hL.1 g).le
  have hN2 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have size_le_theta_pow : 1 ≤ N := by
    have := lt_prime_power_window hL.1 g
    omega
  set b : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P) with hb
  set a : MvPolynomial (Option E.τ ⊕ E.τ) ℤ :=
    -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i) with ha
  set w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i ↦ D (E.y i) with hw
  have hcoeff : ∀ o, mvp_100 (pderiv o P) ≤ 2 ^ N * 2 ^ N := fun o ↦
    (pderiv_degree_and_size_le P o).2.trans (Nat.mul_le_mul (hPb.1.trans hN2) h_le_7851)
  have h_le_1937 : Bounded_1 (3 * N) b := by
    refine ⟨(totalDegree_rename_le _ _).trans ((pderiv_degree_and_size_le P none).1.trans
      (hPb.1.trans (by omega))), ?_⟩
    change mvp_100 b ≤ _
    rw [hb, polynomial_absolute_size_rename Sum.inl_injective]
    refine (hcoeff none).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h_lt_297 : Bounded_1 (3 * N) a := by
    refine ⟨?_, ?_⟩
    · rw [ha, totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : Option E.τ → Option E.τ ⊕ E.τ)
        (pderiv (some i) P)).trans
        ((pderiv_degree_and_size_le P (some i)).1.trans hPb.1)
      omega
    · change mvp_100 a ≤ _
      rw [ha, sum_nat_abs_coeff_neg]
      refine (polynomial_absolute_size_sum_le _ _).trans ?_
      simp only [coeff_norm_mul_variable, polynomial_absolute_size_rename Sum.inl_injective]
      refine (Finset.sum_le_sum fun i _ ↦ hcoeff (some i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, show 3 * N = N + N + N by ring,
        pow_add, pow_add]
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ ((hτ.trans h_loc_11898).trans hN2)
  have hwB : ∀ l, Alg_102 (3 * N) E.y (w l)
    | .inl none => alg_111 (by omega) hx
    | .inl (some i) => alg_111 (by omega) ((hA E g x x hx hx).2.2.2.2.1 i)
    | .inr i => alg_111 (by omega) (hlo_117 i)
  have hq : Quo_100 (3 * N) w (D x) := by
    refine ⟨a, b, h_lt_297, h_le_1937, ?_, ?_⟩
    · simpa [hb, hw, aeval_rename, Sum.elim_comp_inl] using hPx
    · simp only [ha, hb, hw, map_neg, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl,
        Sum.elim_inr]
      linear_combination -hchain
  refine alg_111 ?_ ((hR E (3 * N) _).1 w (D x) hwB hq)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b' ↦ (lt_prime_power_window hL.1 b').le
  have h_loc_18399 : 3 * N ≤ G N := by
    have h1 := Nat.pow_le_pow_right (n := N + 2) (by omega) (show 2 ≤ N + 2 by omega)
    have h2 := hL.1.2 N
    nlinarith
  calc G (3 * N) ≤ G^[3] g := hL.1.1 h_loc_18399
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num) g
    _ ≤ G' g := hL.2 g

end w_arith.V.EffectiveForm_1.Pol_100
