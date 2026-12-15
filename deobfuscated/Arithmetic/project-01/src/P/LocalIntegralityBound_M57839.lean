import P.DifferentiablePointGermMul_M37282
import P.LocalIntegralityBound_M64540

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem TwistedHolomorphicRepresentation.local_integrality_bound [IsLocalRing R] (hF : TwistedHolomorphicRepresentation W R r t B F) (hW : Adj_101 W) (b : period_subring_compatibility r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have integral_of_derivation_valuation_bounds : DifferentiablePointGerm W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.period_transformation hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • exists_kernel_vector_or_bounded_multiplier l := by
      rw [period_pair_smul_1, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • exists_kernel_vector_or_bounded_multiplier l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (exists_kernel_vector_or_bounded_multiplier (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, period_pair_smul_1, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, sym_smul_left, sym_smul_right_2]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, trdeg_of_independent_coordinate_polynomials, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← quadratic_exp_invariant_int_shift, ex_pow_eq_imaginary_unit, ← mul_assoc, ← determinant_product_equations_add, ex_eq_of_sub_even (t := 0) (k * (l.1 ⬝ᵥ l.2)), ex_zero_2,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sum_relation_operators (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := theta_value_scalar_identity hW integral_of_derivation_valuation_bounds period c
  obtain ⟨l, y, hy, one⟩ := b.exists_commuting_lattice_unit (exists_equivariant_coordinate_algebra_1 c)
  have u : IsRat (torsion_card_le_degree_pow r l) := admissible_period_inv_smul (is_rat_lattice_embedding l) r₀
  have h₁ : P c G (torsion_card_le_degree_pow r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.exp_int_mul_sym_mem (exists_equivariant_coordinate_algebra_1 c) (is_rat_lattice_embedding _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.exp_int_mul_sym_mem (is_rat_lattice_embedding _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.exp_int_mul_sym_mem (exists_equivariant_coordinate_algebra_1 c) u (-1))) h₁)
    (b.normalized_period_term_mem hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (field_range_le_of_ratios_generate c) (torsion_card_le_degree_pow r l)) * ex ((1 : ℝ) * sym (field_range_le_of_ratios_generate c) (torsion_card_le_degree_pow r l)) = 1 := by
    simp [← determinant_product_equations_add, ex_zero_2]
  rw [ha, period_lattice_term, show torsion_card_le_degree_pow (r ^ 2 * r ^ j) (up c) = field_range_le_of_ratios_generate c from (integral_generator_mod_prime c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate c) (EvenAutomorphicFunctionConditions W) (r ^ j • z) = T
  rw [trdeg_of_independent_coordinate_polynomials, add_comm _ (field_range_le_of_ratios_generate c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * EvenAutomorphicFunctionConditions W (field_range_le_of_ratios_generate c + torsion_card_le_degree_pow r l) * h₂)

end NumberFieldEmbeddings_1
