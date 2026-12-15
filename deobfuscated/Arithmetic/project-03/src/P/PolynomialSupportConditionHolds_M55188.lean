module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Matrix Complex

variable {g : ℕ}

private lemma dot_mul_vec_comm_of_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma theta_lattice_shift_formula {M : ℕ} (hM : M ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℤ) (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 M τ (z + τ *ᵥ fun k => (M : ℂ) * w k) c =
      exp (-(Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ τ *ᵥ fun k => (M : ℂ) * w k)) -
        2 * Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ z)) * the_102 M τ z c := by
  set v : Fin g → ℂ := fun k => (M : ℂ) * w k with wed_100
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  unfold the_102
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (M • w)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight]
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  set b : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hb
  have hshift : (fun j => (((n + M • w) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + v := by
    funext j
    simp only [hu, wed_100, Pi.add_apply, Pi.smul_apply]
    push_cast [nsmul_eq_mul]
    ring
  have hz : (fun j => (z + τ *ᵥ v) j + ((c.2 j : ℕ) : ℂ) / M) = (z + b) + τ *ᵥ v := by
    funext j
    simp only [hb, Pi.add_apply]
    ring
  have hz' : (fun j => z j + ((c.2 j : ℕ) : ℂ) / M) = z + b := rfl
  have hvb : v ⬝ᵥ b = ((∑ k, w k * (c.2 k : ℕ) : ℤ) : ℂ) := by
    simp only [wed_100, hb, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hshift, hz, hz', ← exp_add]
  have key : -(Real.pi * I * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * (v ⬝ᵥ z) +
      (Real.pi * I * ((u + v) ⬝ᵥ τ *ᵥ (u + v)) + 2 * Real.pi * I * ((u + v) ⬝ᵥ (z + b))) =
      Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + b + τ *ᵥ v)) +
        ((∑ k, w k * (c.2 k : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [add_dotProduct, dotProduct_add, mulVec_add]
    rw [dot_mul_vec_comm_of_symm hτ u v, hvb]
    ring
  rw [key, exp_add (_ + _), exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma eval_homogeneous_component_smul {ι : Type} (P : MvPolynomial ι ℂ) (d : ℕ) (t : ℂ)
    (x : ι → ℂ) :
    eval (t • x) (homogeneousComponent d P) = t ^ d * eval x (homogeneousComponent d P) := by
  rw [homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨-, exists_weighted_homogeneous_monic_relation⟩ := Finset.mem_filter.mp hs
  rw [← exists_weighted_homogeneous_monic_relation]
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

private lemma eval_homogeneous_expansion {ι : Type} (P : MvPolynomial ι ℂ) (x : ι → ℂ) (t : ℂ) :
    eval (t • x) P = (∑ e ∈ Finset.range (P.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent e P)) * Polynomial.X ^ e).eval t := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_homogeneous_component_smul]
  ring

theorem polynomial_support_condition_holds_1 : polynomial_support_condition_5 := by
  intro g M τ σ ε hg hM hτ P hP t z
  set x : Der_100 g M → ℂ := fun c => ε c * the_102 M τ z (σ c) with hx
  let E : (Fin g → ℤ) → ℂ := fun w =>
    exp (-(Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ τ *ᵥ fun k => (M : ℂ) * w k)) -
      2 * Real.pi * I * ((fun k => (M : ℂ) * w k) ⬝ᵥ z))
  set Q : Polynomial ℂ := ∑ e ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent e P)) * Polynomial.X ^ e with h_loc_22225
  have hQ : ∀ w, Q.eval (E w) = 0 := by
    intro w
    have h_loc_4299 : E w • x =
        fun c => ε c * the_102 M τ (z + τ *ᵥ fun k => (M : ℂ) * w k) (σ c) := by
      funext c
      rw [theta_lattice_shift_formula hM.ne' hτ.1 w z (σ c)]
      simp only [Pi.smul_apply, smul_eq_mul, hx, E]
      ring
    rw [h_loc_22225, ← eval_homogeneous_expansion, h_loc_4299]
    exact hP _
  have h_ne_zero_368 : Q = 0 := by
    let eventually_eq_of_equal_invariants : Fin g := ⟨0, hg⟩
    have hpos : 0 < (τ eventually_eq_of_equal_invariants eventually_eq_of_equal_invariants).im := by
      have := hτ.2.diag_pos (i := eventually_eq_of_equal_invariants)
      simpa using this
    let A : ℝ := Real.pi * M ^ 2 * (τ eventually_eq_of_equal_invariants eventually_eq_of_equal_invariants).im
    let exi_122 : ℝ := 2 * Real.pi * M * (z eventually_eq_of_equal_invariants).im
    have hA : 0 < A :=
      mul_pos (mul_pos Real.pi_pos (pow_pos (Nat.cast_pos.mpr hM) 2)) hpos
    have hnorm : ∀ j : ℕ, ‖E (Pi.single eventually_eq_of_equal_invariants (j : ℤ))‖ = Real.exp (A * j ^ 2 + exi_122 * j) := by
      intro j
      have wed_100 : (fun k => (M : ℂ) * (((Pi.single eventually_eq_of_equal_invariants (j : ℤ) : Fin g → ℤ) k : ℤ) : ℂ)) =
          Pi.single eventually_eq_of_equal_invariants ((M : ℂ) * j) := by
        funext k
        by_cases hk : k = eventually_eq_of_equal_invariants
        · subst hk
          simp
        · simp [Pi.single_eq_of_ne hk]
      simp only [E, wed_100]
      rw [norm_exp]
      congr 1
      simp [single_dotProduct, mulVec_single, A, exi_122, mul_re, mul_im]
      ring
    have hrange : (Set.range fun j : ℕ => E (Pi.single eventually_eq_of_equal_invariants (j : ℤ))).Infinite := by
      intro hfin
      obtain ⟨B, hB⟩ := (hfin.image (fun y : ℂ => ‖y‖)).bddAbove
      obtain ⟨j, hj⟩ := exists_nat_gt ((|exi_122| + |B|) / A + 1)
      have h1 : ‖E (Pi.single eventually_eq_of_equal_invariants (j : ℤ))‖ ≤ B := hB ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [hnorm] at h1
      have h2 := Real.add_one_le_exp (A * j ^ 2 + exi_122 * j)
      have h0 : (0 : ℝ) ≤ (|exi_122| + |B|) / A := by positivity
      have h3 : |exi_122| + |B| + A < A * j := by
        rw [div_add_one hA.ne', div_lt_iff₀ hA] at hj
        linarith
      have hj1 : (1 : ℝ) ≤ j := by linarith
      have h4 : -|exi_122| * j ≤ exi_122 * j := mul_le_mul_of_nonneg_right (neg_abs_le exi_122) (by linarith)
      have h5 : 0 ≤ ((j : ℝ) - 1) * (A * j - |exi_122|) :=
        mul_nonneg (by linarith) (by linarith [abs_nonneg B])
      nlinarith [le_abs_self B, abs_nonneg B]
    refine Polynomial.eq_zero_of_infinite_isRoot Q (hrange.mono ?_)
    rintro _ ⟨j, rfl⟩
    exact hQ _
  rw [eval_homogeneous_expansion, ← h_loc_22225, h_ne_zero_368, Polynomial.eval_zero]

end w_arith.AbelianHeights_1
