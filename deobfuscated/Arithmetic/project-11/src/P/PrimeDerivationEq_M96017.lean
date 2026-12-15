import P.IsWeightedHomogeneousPderiv_M29764
import P.WittPolynomialWitness_M39600

noncomputable section
namespace ExplicitBounds_1.Curves_1

variable {K : Type} [Field K]

theorem prime_derivation_eq (p : ℕ) (u : polynomial_algebra K) :
    prime_derivation p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [prime_derivation]

private theorem prime_derivation_homogeneous {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : polynomial_algebra K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) n) :
    (prime_derivation p K u).IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) (n - a) := by
  have e0 : (exponent_table_1 a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [exponent_table_1, ternary_exponent]
  have e1 : (exponent_table_1 a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [exponent_table_1, ternary_exponent]
  have h0 := is_weighted_homogeneous_pderiv hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (is_weighted_homogeneous_pderiv hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [prime_derivation_eq]
  refine weighted_homogeneous_sub h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem weighted_derivative_exponent_formula {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : polynomial_algebra K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) e) (j : ℕ) :
    (weighted_derivative_seq (prime_derivation p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (exponent_table_1 a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [weighted_derivative_seq] using prime_derivation_homogeneous hp a hu
  | succ j ih =>
    have h1 := hg.mul (prime_derivation_homogeneous hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((prime_derivation_homogeneous hp a hg).mul ih)
    rw [map_natCast] at h2
    refine weighted_homogeneous_sub ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem weighted_homogeneous_relation {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g wei_121 u : polynomial_algebra K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) eg)
    (hw : wei_121.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) e) :
    (derivation_combination p (prime_derivation p K) g wei_121 u).IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (weighted_homogeneous_sum_2 _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((weighted_homogeneous_neg_coordinate hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (weighted_derivative_exponent_formula hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end ExplicitBounds_1.Curves_1
