module
public import P.LocallyPrincipalModAevalKer_M64792

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def directional_eval (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem directional_eval_add (p r : MvPolynomial κ ℚ) :
    directional_eval φ v (p + r) = directional_eval φ v p + directional_eval φ v r := by
  simp only [directional_eval, map_add, add_mul, Finset.sum_add_distrib]

theorem directional_eval_sub (p r : MvPolynomial κ ℚ) :
    directional_eval φ v (p - r) = directional_eval φ v p - directional_eval φ v r := by
  simp only [directional_eval, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem directional_eval_mul (p r : MvPolynomial κ ℚ) :
    directional_eval φ v (p * r) = φ p * directional_eval φ v r + φ r * directional_eval φ v p := by
  simp only [directional_eval, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem directional_eval_constant (c : ℚ) : directional_eval φ v (C c) = 0 := by
  simp [directional_eval]

theorem directional_eval_one_1 : directional_eval φ v 1 = 0 := by
  simp [directional_eval]

theorem directional_eval_variable [DecidableEq κ] (k : κ) : directional_eval φ v (X k) = v k := by
  rw [directional_eval, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem directional_eval_pow (p : MvPolynomial κ ℚ) (n : ℕ) :
    directional_eval φ v (p ^ n) = n * φ p ^ (n - 1) * directional_eval φ v p := by
  induction n with
  | zero => simp [directional_eval_one_1]
  | succ n ih =>
    rw [pow_succ, directional_eval_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem directional_eval_zero_of_mem_span {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, directional_eval φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : directional_eval φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [directional_eval]
  | add x y _ _ hx hy => rw [directional_eval_add, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, directional_eval_mul, hx, (hφ x).2 (hsq hxm)]
    ring

theorem directional_eval_rename_1 [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    directional_eval φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [directional_eval_constant]
  | add p r hp hr =>
    simp only [map_add, directional_eval_add, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, directional_eval_mul, directional_eval_variable, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem map_eval_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem directional_eval_polynomial_chain (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, directional_eval φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    directional_eval φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * directional_eval φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, directional_eval_add, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      directional_eval_mul, directional_eval_pow, hρ, map_mul, map_pow, map_natCast]
    ring

theorem exists_approximate_root {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have exists_weighted_homogeneous_monic_relation : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have eva_108 : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => exists_weighted_homogeneous_monic_relation (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
      exact ih _ hlt G.derivative eva_108 h0 rfl
    · exact ⟨G, hx, h0⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound
