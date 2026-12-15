module
public import P.ArithmeticSpecialization_M44687
public import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial

def valuation_exponent_bound (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def frame_coordinate_specialization (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def density_operator_polynomial (b : TensorDensityOperator d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * frame_coordinate_specialization b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem eval_coordinate_transform {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (frame_coordinate_specialization u i) =
      coordinate_transform_triple u (x i) := by
  fin_cases u <;> simp [frame_coordinate_specialization, coordinate_transform_triple]

theorem eval_adapted_coordinates {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : TensorDensityOperator d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (density_operator_polynomial b) =
      b.exists_valuation_adapted_coordinates ζ x := by
  cases h : b.shift <;> simp [density_operator_polynomial, TensorDensityOperator.exists_valuation_adapted_coordinates, h, eval_coordinate_transform]

theorem total_degree_coordinate_transform_le (u : Fin 3) (i : Fin d) : (frame_coordinate_specialization u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [frame_coordinate_specialization, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [frame_coordinate_specialization, totalDegree_X]

theorem coefficient_height_coordinate_transform_le (u : Fin 3) (i : Fin d) : coefficient_height (frame_coordinate_specialization u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), coefficient_height (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, coefficient_height_monomial_le]; rfl
  fin_cases u
  · simp [frame_coordinate_specialization, hX]
  · show coefficient_height (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (coefficient_height_add_le _ _).trans ?_
    rw [coefficient_height_neg, coefficient_height_one, hX]
  · simp [frame_coordinate_specialization, hX]

theorem density_poly_total_degree_le (b : TensorDensityOperator d) : (density_operator_polynomial b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.eventual_galois_of_transcendence_basis : ℕ) < d.factorial := b.eventual_galois_of_transcendence_basis.2
    have hjk : j * (b.eventual_galois_of_transcendence_basis : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := total_degree_coordinate_transform_le b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.eventual_galois_of_transcendence_basis : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem density_poly_height_le (b : TensorDensityOperator d) : coefficient_height (density_operator_polynomial b) ≤ 3 * d.factorial := by
  have hX : coefficient_height (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, coefficient_height_monomial_le]; rfl
  have h_loc_5629 : ∀ j, coefficient_height (X none ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * frame_coordinate_specialization b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (coefficient_height_mul_le _ _).trans (by
      have := (coefficient_height_pow_le (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.eventual_galois_of_transcendence_basis : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [coefficient_height_coordinate_transform_le b.coord ((b.perm ^ j) b.start)])
  have hsum : coefficient_height (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * frame_coordinate_specialization b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (coefficient_height_sum_le_2 _ _).trans ((Finset.sum_le_sum fun j _ => h_loc_5629 j).trans (by simp [mul_comm]))
  have hc : coefficient_height (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [coefficient_height_one, coefficient_height_zero]
  have hpos := d.factorial_pos
  refine (coefficient_height_add_le _ _).trans ?_
  omega

theorem three_mul_le_two_pow (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem density_poly_field_condition (b : TensorDensityOperator d) : projective_point_field_condition 2 (valuation_exponent_bound d) (density_operator_polynomial b) := by
  have hpos := d.factorial_pos
  have h_loc_14487 : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(density_poly_total_degree_le b).trans h_loc_14487, (density_poly_height_le b).trans
    ((three_mul_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold valuation_exponent_bound
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem density_poly_pow_field_condition (b : TensorDensityOperator d) : projective_point_field_condition 2 (valuation_exponent_bound d) (density_operator_polynomial b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (coefficient_height_pow_le _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (density_poly_total_degree_le b)
    unfold valuation_exponent_bound
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((density_poly_height_le b).trans (three_mul_le_two_pow _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold valuation_exponent_bound
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem projective_point_field_condition.split_norm_sum_estimate {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : projective_point_field_condition 2 m P) (hmn : m ≤ n) :
    projective_point_field_condition 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem polynomial_sequence_principle : sequence_predicate_principle tensor_density_laurent_representation_bound :=
  ⟨valuation_exponent_bound, fun _ _ hG d b => ⟨density_operator_polynomial b, density_operator_polynomial b ^ d.factorial, (density_poly_field_condition b).split_norm_sum_estimate (hG d),
    (density_poly_pow_field_condition b).split_norm_sum_estimate (hG d), fun K _ ζ x =>
      ⟨eval_adapted_coordinates ζ x b, by rw [map_pow, eval_adapted_coordinates]; rfl⟩⟩⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
