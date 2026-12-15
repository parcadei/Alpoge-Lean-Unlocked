module
public import P.TriangularWeightAdd_M68474
public import P.DetMemSubfield_M99264

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem residue_character_mem_subfield (M : ℕ) : residue_character_component M ∈ complex_subfield M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def derivation_lattice_coordinate (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def theta_quadratic_exponent (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (p : upper_triangular_indices g) : ℤ :=
  derivation_lattice_coordinate M c n p.1.1 * derivation_lattice_coordinate M c n p.1.2

private def theta_multiset_coefficient (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    residue_character_component M ^ (8 * ∑ j, derivation_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ))

private theorem cast_lattice_coordinate {M : ℕ} (hM : 0 < M) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    (derivation_lattice_coordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [derivation_lattice_coordinate]
  push_cast
  field_simp

private theorem level_coefficient_mem_complex_subfield {M : ℕ} (s : Multiset (Fin g)) (c : Der_100 g M) (n : Fin g → ℤ) :
    theta_multiset_coefficient s M c n ∈ complex_subfield M := by
  refine mul_mem ?_ (zpow_mem (residue_character_mem_subfield M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [weighted_degree_cons]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem theta_exponent_triangular_1 (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) :
    triangular_exponent_condition (theta_quadratic_exponent M c n) := by
  intro p
  simp only [theta_quadratic_exponent, diagonal_index, abs_mul]
  have h := two_mul_le_add_sq |derivation_lattice_coordinate M c n p.1.1| |derivation_lattice_coordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem finite_theta_weight_sublevel {M : ℕ} (hM : 0 < M) (c : Der_100 g M) (B : ℕ) :
    {n : Fin g → ℤ | triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ B := hn
  simp only [triangular_index_weight_1, theta_quadratic_exponent, diagonal_index] at hn
  have hj : ∀ j, derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => derivation_lattice_coordinate M c n i * derivation_lattice_coordinate M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (derivation_lattice_coordinate M c n j)
    have h2 := Int.le_self_sq (-derivation_lattice_coordinate M c n j)
    simp only [derivation_lattice_coordinate] at h h1 h2
    rcases le_or_gt 0 (n j) with form_nonneg_of_mem | form_nonneg_of_mem
    · nlinarith [mul_le_mul_of_nonneg_right hM1 form_nonneg_of_mem]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 form_nonneg_of_mem.le]

private theorem theta_summand_expansion {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (n : Fin g → ℤ) (x : polynomial_grid g → ℂ) :
    theta_multiset_coefficient s M c n * theta_exponential_summand M 0 (theta_quadratic_exponent M c n) x =
      weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_series_lattice_term (matrix_of_coordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := cast_lattice_coordinate hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (theta_quadratic_exponent M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [theta_quadratic_exponent, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, derivation_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [theta_multiset_coefficient, theta_exponential_summand, theta_series_lattice_term, matrix_of_coordinates, symmetric_quadratic_form_eq_sum, pow_zero, one_mul,
    Complex.exp_add, residue_character_component, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem multiset_index_defined_over {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M) :
    defined_over_with_bound (complex_subfield M) M (polynomial_index_of_multiset s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, theta_quadratic_exponent M c, theta_multiset_coefficient s M c, level_coefficient_mem_complex_subfield s c,
    theta_exponent_triangular_1 M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact finite_theta_weight_sublevel hM c B
  · have hs := summable_norm_theta_derivative s (τ := matrix_of_coordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [theta_summand_expansion hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem defined_over_of_mem_alg_fin {M : ℕ} (hM : 0 < M) {F : polynomial_index_space_1 g} (hF : F ∈ level_polynomial_algebra g M) :
    defined_over_with_bound (complex_subfield M) M F := by
  unfold level_polynomial_algebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact defined_over_algebra_map M (residue_character_mem_subfield M)
    · exact distinguished_index_defined_over _ M
    · exact multiset_index_defined_over hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (polynomial_index_space_1 g) r = algebraMap ℂ (polynomial_index_space_1 g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (polynomial_index_space_1 g)) ((algebraMap ℂ (polynomial_index_space_1 g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact defined_over_algebra_map M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end w_arith.AbelianHeights_1
