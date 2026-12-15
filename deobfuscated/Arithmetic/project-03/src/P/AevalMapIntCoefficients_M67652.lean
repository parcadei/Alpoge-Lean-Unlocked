module
public import P.AevalMapIntCoefficients_M07045

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_map_int_coefficients (P : WeightedGenerators g M) (G : MvPolynomial P.sta_100 ℤ) :
    aeval P.standard_monomial (map_int_coefficients ℚ G) = aeval P.standard_monomial G := by
  change aeval P.standard_monomial (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem exists_integer_multiple_polynomial_2 {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, map_int_coefficients ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_int_coefficients, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, map_int_coefficients, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem map_int_weighted_component {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    map_int_coefficients ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (map_int_coefficients ℚ z) := by
  ext e
  simp only [map_int_coefficients, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem aeval_weighted_component_eq_zero (P : WeightedGenerators g M)
    {k : MvPolynomial P.sta_100 ℚ} (hk : aeval P.standard_monomial k = 0) (m : ℕ) :
    aeval P.standard_monomial (weightedHomogeneousComponent P.weighted_norm_mul_le m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := exists_integer_multiple_polynomial_2 k
  have h_loc_8439 : z ∈ P.valuation_approximation_of_dedekind := by
    rw [WeightedGenerators.valuation_approximation_of_dedekind, RingHom.mem_ker, ← aeval_map_int_coefficients, hz, map_mul, hk, mul_zero]
  have h := P.weighted_homogeneous_component_mem h_loc_8439 m
  rw [WeightedGenerators.valuation_approximation_of_dedekind, RingHom.mem_ker, ← aeval_map_int_coefficients, map_int_weighted_component, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (relative_polynomial g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem weighted_component_zero_mul {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun norm_bound_operator_action hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff norm_bound_operator_action.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w norm_bound_operator_action.1 = d := hT ha
      have h2 : Finsupp.weight w norm_bound_operator_action.1 + Finsupp.weight w norm_bound_operator_action.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem map_weighted_generator (P : WeightedGenerators g M)
    (σ₀ : Der_100 g 2 → Der_100 g M) :
    (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.weighted_norm_mul_le) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.sta_100 ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.weighted_norm_mul_le (Sum.inl (σ₀ s))
  have hcard : Fintype.card (Der_100 g 2) = 4 ^ g := by
    simp only [Der_100, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [characteristic_variable_polynomial, map_int_coefficients, map_prod] using h

theorem weighted_generator_specialization {P : WeightedGenerators g M} {m : ℕ} (f : Fin m → MvPolynomial P.sta_100 ℤ)
    (hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind) (hlo_136 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : Der_100 g 2 → Der_100 g M) (n : (Der_100 g 2 → Der_100 g M) → ℤ)
    (hreg : ∀ x, map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n) * x ∈ weighted_generator_transform P f σ₀ → x ∈ weighted_generator_transform P f σ₀) :
    polynomial_index_of_multiplicities M n ≠ 0 := by
  intro h0
  have hch : derivation_exponent_polynomial (η := P.η) n ∈ P.valuation_approximation_of_dedekind := by
    rw [WeightedGenerators.valuation_approximation_of_dedekind, RingHom.mem_ker, P.aeval_standard_monomial_transform, h0, map_zero]
  obtain ⟨N, hN, h_arg_7303⟩ := hlo_136 _ hch
  have h1 : map_int_coefficients ℚ (N • derivation_exponent_polynomial (η := P.η) n) ∈ weighted_generator_transform P f σ₀ := by
    have h := Ideal.mem_map_of_mem (map_int_coefficients ℚ) h_arg_7303
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have bounded_field_representation_one : (1 : MvPolynomial P.sta_100 ℚ) ∈ weighted_generator_transform P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp bounded_field_representation_one
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.standard_monomial (weightedHomogeneousComponent P.weighted_norm_mul_le 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.weighted_norm_mul_le).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.weighted_norm_mul_le 0
      (c none * Option.elim none (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)) fun j => map_int_coefficients ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact weighted_component_zero_mul (map_weighted_generator P σ₀)
      (by positivity) _
  have blo_104 : ∀ j, aeval P.standard_monomial (weightedHomogeneousComponent P.weighted_norm_mul_le 0
      (c (some j) * Option.elim (some j) (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)) fun j => map_int_coefficients ℚ (f j))) = 0 := by
    intro j
    refine aeval_weighted_component_eq_zero P ?_ 0
    rw [Option.elim_some, map_mul, aeval_map_int_coefficients, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, blo_104, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end w_arith.AbelianHeights_1.PolynomialRelations_11
