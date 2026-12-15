import P.SemilinearDegreeTransfer_M02351

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem eval_smul_of_homogeneous_ternary {ι : Type} {G : MvPolynomial ι ℂ} (hG : G.IsHomogeneous n) (c : ℂ)
    (p : ι → ℂ) : eval (c • p) G = c ^ n * eval p G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hG (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

private theorem homogeneous_components_vanish_of_infinite_scalars {ι : Type} {G : MvPolynomial ι ℂ} {p : ι → ℂ}
    (h : {c : ℂ | eval (c • p) G = 0}.Infinite) (k : ℕ) : eval p (homogeneousComponent k G) = 0 := by
  rcases lt_or_ge G.totalDegree k with hk | hk
  · rw [homogeneousComponent_eq_zero _ _ hk, map_zero]
  let A : Polynomial ℂ :=
    ∑ i ∈ Finset.range (G.totalDegree + 1), Polynomial.monomial i (eval p (homogeneousComponent i G))
  have hA : A = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot A (h.mono fun c hc => ?_)
    rw [Set.mem_ofPred_eq, ← sum_homogeneousComponent G, map_sum] at hc
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, A, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← hc]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_smul_of_homogeneous_ternary (homogeneousComponent_isHomogeneous i G), mul_comm]
  have h2 := congrArg (fun B => Polynomial.coeff B k) hA
  simpa [A, Polynomial.coeff_monomial, Nat.lt_succ_iff, hk] using h2

private theorem theta_lattice_translation (hM : M ≠ 0) (h : Ω.IsSymm) (z : Fin g → ℂ) (m : Fin g → ℤ) {w : Fin g → ℂ}
    (hw : ∀ j, w j = M * m j) (c : Der_100 g M) :
    the_102 M Ω (z + Ω *ᵥ w) c = ex (-(w ⬝ᵥ Ω *ᵥ w + 2 * (w ⬝ᵥ z))) * the_102 M Ω z c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [the_102, the_102, ← tsum_mul_left, ← (Equiv.addRight ((M : ℤ) • m)).tsum_eq
    fun l : Fin g → ℤ => ex (-(w ⬝ᵥ Ω *ᵥ w + 2 * (w ⬝ᵥ z))) * _]
  refine tsum_congr fun l => ?_
  let b : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M
  have e₁ : (fun j => (((l + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) =
      (fun j => (l j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + w := by
    funext j
    simp [hw, add_right_comm]
  have e₂ : ∀ y : Fin g → ℂ, (fun j => y j + ((c.2 j : ℕ) : ℂ) / M) = y + b := fun _ => rfl
  have e₃ : w ⬝ᵥ b = (∑ j, m j * (c.2 j : ℕ) : ℤ) := by
    rw [dotProduct, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hw, b]
    push_cast
    field_simp
  simp only [Equiv.coe_addRight, e₁, e₂]
  generalize (fun j => (l j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u
  rw [← mul_one (Complex.exp _), ← ex_even_int (∑ j, m j * (c.2 j : ℕ)), ← e₃, ex, ex, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, mulVec_add, dot_mulvec_comm_of_symmetric h w u]
  ring

theorem transformed_theta_components_vanish (hg : g ≠ 0) (hM : M ≠ 0) (h : Adj_101 Ω) {ι : Type} (σ : ι → Der_100 g M)
    (ε : ι → ℂ) {G : MvPolynomial ι ℂ} (hG : ∀ z, eval (fun c => ε c * the_102 M Ω z (σ c)) G = 0) (k : ℕ)
    (z : Fin g → ℂ) : eval (fun c => ε c * the_102 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  let w : ℕ → Fin g → ℂ := fun t => Pi.single i ((M * t : ℕ) : ℂ)
  let F : ℕ → ℂ := fun t => ex (-(w t ⬝ᵥ Ω *ᵥ w t + 2 * (w t ⬝ᵥ z)))
  have hF : ∀ t, ‖F t‖ = Real.exp ((M * t : ℕ) * (Real.pi * ((M * t : ℕ) * (Ω i i).im + 2 * (z i).im))) := fun t => by
    simp only [F, w, ex, Complex.norm_exp, single_dotProduct, mulVec_single]
    generalize M * t = s
    congr 1
    simp
    ring
  have hY : 0 < (Ω i i).im := h.2.diag_pos
  have h1 : Filter.Tendsto (fun t : ℕ => ((M * t : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hM))
  have h2 : Filter.Tendsto (fun t => ‖F t‖) Filter.atTop Filter.atTop := by
    simp only [hF]
    exact Real.tendsto_exp_atTop.comp (h1.atTop_mul_atTop₀ (Filter.Tendsto.const_mul_atTop Real.pi_pos
      (Filter.tendsto_atTop_add_const_right _ _ (h1.atTop_mul_const hY))))
  have h3 : (Set.range F).Infinite := Set.Infinite.of_image norm (Set.infinite_of_not_bddAbove (by
    rw [← Set.range_comp]
    exact Filter.not_bddAbove_of_tendsto_atTop h2))
  refine homogeneous_components_vanish_of_infinite_scalars (h3.mono ?_) k
  rintro _ ⟨t, rfl⟩
  rw [Set.mem_ofPred_eq, ← hG (z + Ω *ᵥ w t)]
  congr 2
  funext c
  rw [theta_lattice_translation hM h.1 z (Pi.single i t) fun j => ?_, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  by_cases hj : j = i <;> simp [w, hj]

theorem theta_value_genus_zero (Ω : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ) (c : Der_100 0 M) :
    the_102 M Ω z c = 1 := by
  simp [the_102, dotProduct]

end NumberFieldEmbeddings_1
