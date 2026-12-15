import P.NormalizedGapBasisBound_M18191

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : period_coordinate_space (Fin h)}
  {B B' : period_coordinate_space (Fin h) → period_coordinate_space (Fin h) → ℝ} {F G : period_coordinate_space (Fin h) →
    ℂ} {v w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)}

theorem TwistedHolomorphicRepresentation.local_integrality_bound [IsLocalRing R] (hF : TwistedHolomorphicRepresentation W R r t B F) (hW : is_period_matrix W)
    (b : period_subring_compatibility r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * real_pairing a c)
    (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : period_coordinate_space (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) :=
    ⟨_, rfl⟩
  have integral_of_derivation_valuation_bounds : period_transformation_law W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.period_transformation hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, period_translate (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G :=
    fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • period_lattice_vector (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) =
      r ^ 2 • period_lattice_vector l := by
      rw [period_lattice_vector_zsmul, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul,
        inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • period_lattice_vector l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = real_pairing
      (period_lattice_vector (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, period_lattice_vector_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, real_pairing_smul_left_1,
        real_pairing_smul_left_1, real_pairing_smul_right_2]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [period_translate, hG, Pi.smul_apply, smul_eq_mul, stable_of_integral_pairing, smul_add,
      Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← complex_phase_eq_neg_one_pow, complex_phase_pow, ← mul_assoc, ← complex_phase_add,
      complex_phase_eq_of_even_shift_1 (t := 0) (k * (l.1 ⬝ᵥ l.2)), complex_phase_zero,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sum_residue_action (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by
      rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by
    simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := theta_value_scalar_identity hW integral_of_derivation_valuation_bounds period c
  obtain ⟨l, y, hy, one⟩ := b.exists_commuting_lattice_unit (residue_coordinates_admissible c)
  have u : admissible_period_coordinates (torsion_card_le_degree_pow r l) := admissible_period_inv_smul (period_lattice_vector_condition l) r₀
  have h₁ : residue_action_on_period_function c G (torsion_card_le_degree_pow r l) ∈ R := by
    rw [residue_action_on_period_function, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by
      simpa using b.phase_pairing_mem (residue_coordinates_admissible c)
        (period_lattice_vector_condition _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((integer_series_to_laurent d).1 ⬝ᵥ (integer_series_to_laurent d).2 : ℤ))
        (R.mul_mem (by
          simpa using b.phase_pairing_mem (period_lattice_vector_condition _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • integer_series_to_laurent d) using 2
    rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_add, period_lattice_vector_zsmul, Int.cast_natCast, pow_succ r j,
      Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem
    (R.mul_mem (R.mul_mem hy (b.phase_pairing_mem (residue_coordinates_admissible c) u
    (-1))) h₁)
    (b.normalized_period_term_mem hW hr hz j (integer_series_to_laurent c)) using 1
  have h₂ : complex_phase ((-1 : ℤ) * real_pairing (residue_period_coordinates c) (torsion_card_le_degree_pow r l)) * complex_phase
    ((1 : ℝ) * real_pairing (residue_period_coordinates c) (torsion_card_le_degree_pow r l)) = 1 := by
    simp [← complex_phase_add, complex_phase_zero]
  rw [ha, period_lattice_term,
    show torsion_card_le_degree_pow (r ^ 2 * r ^ j) (integer_series_to_laurent c) = residue_period_coordinates c
    from (residue_vector_eq_inv_smul_period c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize stable_of_integral_pairing 1 (residue_period_coordinates c) (theta_value_1 W) (r ^ j • z) = T
  rw [stable_of_integral_pairing, add_comm _ (residue_period_coordinates c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * theta_value_1 W
    (residue_period_coordinates c + torsion_card_le_degree_pow r l) * h₂)

end NumberFieldEmbeddings_1
