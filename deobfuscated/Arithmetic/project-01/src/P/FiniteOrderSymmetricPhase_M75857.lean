import P.ApproximateTranslationWeightBound_M48846
import P.SkewPairingOfTendsto_M62452

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix is_dependent_over_set

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem finite_order_symmetric_phase (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← ex_int_mul, ← ex_even_int q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem finite_order_exp_integer_sym {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_lattice_embedding l l'
  rw [← h₂, ← h₄, sym_smul_left, sym_smul_right_2] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have eventually_eq_of_equal_invariants : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert finite_order_symmetric_phase (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem weight_eq_mul_theta_coefficient (h : Adj_101 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : FiniteRelationWitnesses (Fin g) 2) :
    ∃ (u : ℂ) (r : FiniteRelationWitnesses (Fin g) M), IsOfFinOrder u ∧ trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) (torsion_card_le_degree_pow M l) = u * theta_coefficient M Ω r := by
  obtain ⟨n, r, e⟩ := normalized_generic_point_eq_exp h M₀ hM l b
  refine ⟨_, r, ?_, (generic_point_eq_orbit_eval h _ b).symm.trans e⟩
  rw [← ex_int_mul]
  simpa using finite_order_symmetric_phase (n * (1 / M ^ (2 : ℕ)))

theorem theta_coefficient_eq_phase_mul_constant (h : Adj_101 Ω) (c : FiniteRelationWitnesses (Fin g) 8) :
    theta_coefficient 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * theta_constant Ω c := by
  have e := generic_point_eq_orbit_eval h 0 c
  simp only [trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add, Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul, exi_109, valuation_comparison_of_linear_forms, of_apply] at e
  simp only [theta_coefficient, ← e, exists_glued_residue_data, ex, Option.elim, one_mul, ← tsum_mul_left, theta_constant]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [field_range_le_of_ratios_generate, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [complex_of_rooted_direction_system]; push_cast; ring

theorem theta_fourth_power_expansion (h : Adj_101 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : FiniteRelationWitnesses (Fin g) M) :
    ∃ (u : FiniteRelationWitnesses (Fin g) 2 → ℂ) (s : _ → FiniteRelationWitnesses (Fin g) M) (t : _ → FiniteRelationWitnesses (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * theta_coefficient M Ω r ^ 4 = ∑ d, u d * (theta_coefficient M Ω (s d) * theta_constant Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ a : Fin 4 → auxiliary_index_type (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i + exists_coordinate_slice_degree_lt_three b)) := (automorphic_norm_of_orbit_approximation h two_ne_zero).exists_shift_norm_prod_ge
  have e := hc ![exists_coordinate_slice_degree_lt_three r + exists_coordinate_slice_degree_lt_three r, 0, 0, 0]
  have mat_110 : ((2 : ℕ) : ℚ)⁻¹ • (exists_coordinate_slice_degree_lt_three r + exists_coordinate_slice_degree_lt_three r) = exists_coordinate_slice_degree_lt_three r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (-exists_coordinate_slice_degree_lt_three r)) = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three r)) := (automorphic_norm_of_orbit_approximation h two_ne_zero).even _
  have real {m : ℕ} (b : FiniteRelationWitnesses (Fin g) m) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
  have sum (b : FiniteRelationWitnesses (Fin g) 2) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three r + exists_coordinate_slice_degree_lt_three r + exists_coordinate_slice_degree_lt_three b) = torsion_card_le_degree_pow M (up r + up r) + field_range_le_of_ratios_generate b := by
    rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, ← integral_generator_mod_prime]
    ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
  have zero : torsion_card_le_degree_pow (ν := Fin g) 8 0 = 0 := by rw [torsion_card_le_degree_pow, lattice_embedding_zero, smul_zero]
  choose u s hu k using weight_eq_mul_theta_coefficient h M₀ hM (up r + up r)
  choose u' t hu' k' using weight_eq_mul_theta_coefficient h (M := 8) (by decide) (by decide) 0
  simp only [zero, trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add, Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul,
    theta_coefficient_eq_phase_mul_constant h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, mat_110, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((finite_order_symmetric_phase (c d + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three d) (exists_coordinate_slice_degree_lt_three r + exists_coordinate_slice_degree_lt_three r))).mul ((finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d)
    (b := torsion_card_le_degree_pow M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (finite_order_symmetric_phase (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [theta_coefficient, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : EvenAutomorphicFunctionConditions Ω (torsion_card_le_degree_pow M (up r + up r) + field_range_le_of_ratios_generate d) =
      ex ((-1 : ℤ) * sym (field_range_le_of_ratios_generate d) (torsion_card_le_degree_pow M (up r + up r))) * (u d * theta_coefficient M Ω (s d)) := by
    rw [← k, trdeg_of_independent_coordinate_polynomials, ← mul_assoc, ← determinant_product_equations_add]
    simp [ex_zero_2]
  rw [this]
  ring

end NumberFieldEmbeddings_1
