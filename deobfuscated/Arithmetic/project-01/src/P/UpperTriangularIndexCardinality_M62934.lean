module
public import P.UpperTriangularIndexCardinality_M24456

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex

variable {g M : ℕ}

private def theta_lattice_coordinate (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def triangular_weight (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (p : upper_triangular_indices g) : ℤ :=
  theta_lattice_coordinate M c n p.1.1 * theta_lattice_coordinate M c n p.1.2

private def integral_rank_pairing (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, theta_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ)

private def derivation_index_weight (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => theta_lattice_coordinate M c n j).prod

private def extend_subset_coefficients_1 (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * residue_character_component M ^ integral_rank_pairing M c n

private theorem theta_coordinate_complex_cast (hM : 0 < M) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    (theta_lattice_coordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [theta_lattice_coordinate]
  push_cast
  field_simp

private theorem theta_exponent_triangular (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) :
    triangular_exponent_condition (triangular_weight M c n) := by
  intro p
  simp only [triangular_weight, diagonal_index, abs_mul]
  have h := two_mul_le_add_sq |theta_lattice_coordinate M c n p.1.1| |theta_lattice_coordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem abs_theta_coordinate_le_weight (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    |theta_lattice_coordinate M c n j| ≤ triangular_index_weight_1 (triangular_weight M c n) := by
  have h1 : theta_lattice_coordinate M c n j * theta_lattice_coordinate M c n j ≤ triangular_index_weight_1 (triangular_weight M c n) := by
    unfold triangular_index_weight_1 triangular_weight diagonal_index
    exact Finset.single_le_sum (f := fun i => theta_lattice_coordinate M c n i * theta_lattice_coordinate M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |theta_lattice_coordinate M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem finite_bounded_weight_indices (hM : 0 < M) (c : Der_100 g M) (B : ℕ) :
    {n : Fin g → ℤ | triangular_index_weight_1 (triangular_weight M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : triangular_index_weight_1 (triangular_weight M c n) ≤ B := hn
  have hj : ∀ j, |theta_lattice_coordinate M c n j| ≤ B := fun j => (abs_theta_coordinate_le_weight c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [theta_lattice_coordinate] at h
    rcases le_or_gt 0 (n j) with form_nonneg_of_mem | form_nonneg_of_mem
    · nlinarith [mul_le_mul_of_nonneg_right hM1 form_nonneg_of_mem]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 form_nonneg_of_mem.le]

private theorem theta_series_coordinate_term (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (n : Fin g → ℤ) (x : polynomial_grid g → ℂ) :
    extend_subset_coefficients_1 s M c n * theta_exponential_summand M 0 (triangular_weight M c n) x =
      weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_series_lattice_term (matrix_of_coordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := theta_coordinate_complex_cast hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (triangular_weight M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [triangular_weight, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, theta_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [extend_subset_coefficients_1, integral_rank_pairing, theta_exponential_summand, theta_series_lattice_term, matrix_of_coordinates, symmetric_quadratic_form_eq_sum, pow_zero, one_mul,
    Complex.exp_add, residue_character_component, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem summable_weighted_theta_1 (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M) (x : complex_coordinate_domain g) :
    HasSum (fun n => extend_subset_coefficients_1 s M c n * theta_exponential_summand M 0 (triangular_weight M c n) x.1) ((polynomial_index_of_multiset s M c).1 x) ∧
      Summable fun n => ‖extend_subset_coefficients_1 s M c n * theta_exponential_summand M 0 (triangular_weight M c n) x.1‖ := by
  have hs := summable_norm_theta_derivative s (τ := matrix_of_coordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [theta_series_coordinate_term hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem polynomial_index_coeff_eq_sum (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (m : upper_triangular_indices g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, triangular_weight M c n = m) ∧
      fourier_coefficient_linear_map M 0 m (polynomial_index_of_multiset s M c) = ∑ n ∈ S, extend_subset_coefficients_1 s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ triangular_index_weight_1 (triangular_weight M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact finite_bounded_weight_indices hM c B
  rw [period_series_of_locally_finite_weights hM (d := fun _ => 0) (theta_exponent_triangular M c) hfin
    (summable_weighted_theta_1 hM s c) 0 m]
  refine ⟨(finite_bounded_weight_indices hM c (triangular_index_weight_1 m).toNat).toFinset.filter fun n => triangular_weight M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (finite_bounded_weight_indices hM c (triangular_index_weight_1 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem derivation_weight_cons (j : Fin g) (s : Multiset (Fin g)) (c : Der_100 g M) (n : Fin g → ℤ) :
    derivation_index_weight (j ::ₘ s) M c n = theta_lattice_coordinate M c n j * derivation_index_weight s M c n := by
  simp [derivation_index_weight]

private theorem scaled_shift_product_eq_index_weight (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = derivation_index_weight s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [weighted_degree_1, derivation_index_weight]
  | cons j s ih =>
    rw [weighted_degree_cons, Multiset.card_cons, pow_succ, derivation_weight_cons, Int.cast_mul, ← ih, theta_coordinate_complex_cast hM]
    ring

private theorem abs_index_weight_le_pow_card (s : Multiset (Fin g)) (c : Der_100 g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |theta_lattice_coordinate M c n j| ≤ T) : |derivation_index_weight s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [derivation_index_weight]
  | cons j s ih =>
    rw [derivation_weight_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem card_exponent_fiber_le_two_pow (hM : 0 < M) (c : Der_100 g M) (m : upper_triangular_indices g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, triangular_weight M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ theta_lattice_coordinate M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : theta_lattice_coordinate M c n j * theta_lattice_coordinate M c n j = theta_lattice_coordinate M c n' j * theta_lattice_coordinate M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (diagonal_index j)
      simpa [triangular_weight, diagonal_index] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : theta_lattice_coordinate M c n j = theta_lattice_coordinate M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ theta_lattice_coordinate M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ theta_lattice_coordinate M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [theta_lattice_coordinate] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem residue_character_pow_eq_one (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem residue_character_zpow_mod (hM : 0 < M) (e : ℤ) :
    residue_character_component M ^ e = residue_character_component M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : residue_character_component M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, residue_character_pow_eq_one hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem scaled_multiset_polynomial_degree (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M) :
    polynomial_matrix_bounds M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • polynomial_index_of_multiset s M c) := by
  classical
  refine ⟨(defined_over_with_bound.mono le_top (multiset_index_defined_over hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * theta_partial_derivative s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := polynomial_index_coeff_eq_sum hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(integral_rank_pairing M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (integral_rank_pairing M c n) hK
      have h2 := Int.emod_nonneg (integral_rank_pairing M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then derivation_index_weight s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [extend_subset_coefficients_1, ← mul_assoc, scaled_shift_product_eq_index_weight hM, residue_character_zpow_mod hM]
  · have hT : ∀ n ∈ S, |derivation_index_weight s M c n| ≤ (((triangular_index_weight_1 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => abs_index_weight_le_pow_card s c n fun j => (abs_theta_coordinate_le_weight c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (triangular_index_weight_1 m)])
    have hcard := card_exponent_fiber_le_two_pow hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then derivation_index_weight s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then derivation_index_weight s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |derivation_index_weight s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((triangular_index_weight_1 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((triangular_index_weight_1 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((triangular_index_weight_1 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem upper_triangular_index_cardinality (g : ℕ) : Fintype.card (upper_triangular_indices g) = lattice_pair_comparison g := by
  unfold lattice_pair_comparison
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def grid_index_multiset : polynomial_grid g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def frame_grid_index (M : ℕ) (f : Frame g M) (s t : polynomial_grid g) : polynomial_index_space_1 g :=
  ((M : ℂ) ^ Multiset.card (grid_index_multiset t)) • polynomial_index_of_multiset (grid_index_multiset t) M (f s)

private theorem distinguished_polynomial_product_degree (hM : 0 < M) (c : Der_100 g M) (t : polynomial_grid g) :
    w_arith.AnalyticHypotheses.holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • distinguished_polynomial_index g) *
        ((M : ℂ) ^ Multiset.card (grid_index_multiset t)) • polynomial_index_of_multiset (grid_index_multiset t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [theta_constant, Derivation.leibniz, single_distinguished_apply]
  cases t with
  | none =>
    simp [polynomial_index_none_eq_zero, grid_index_multiset]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [polynomial_index_pair_insert, grid_index_multiset, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem polynomial_index_determinant_formula (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * lattice_pair_comparison g)) • frame_index M f = distinguished_polynomial_index g ^ height_exponent g * (Matrix.of (frame_grid_index M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := upper_triangular_index_cardinality g
  have hk : height_exponent g = lattice_pair_comparison g + (2 * g + 3) := by
    simp only [height_exponent]
    ring
  have hA : (Matrix.of fun s t : polynomial_grid g =>
      w_arith.AnalyticHypotheses.holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (f s))) =
      Matrix.of fun s t => (fun t : polynomial_grid g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • distinguished_polynomial_index g) t *
        Matrix.of (frame_grid_index M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, distinguished_polynomial_product_degree hM]
    rfl
  have blo_104 : w_arith.AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun s => theta_constant M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • distinguished_polynomial_index g) ^ lattice_pair_comparison g * (Matrix.of (frame_grid_index M f)).det := by
    rw [w_arith.AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * lattice_pair_comparison g) * ((2 * Real.pi * I) ^ lattice_pair_comparison g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ lattice_pair_comparison g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (polynomial_index_space_1 g) ((M : ℂ) ^ (2 * lattice_pair_comparison g)) *
      algebraMap ℂ (polynomial_index_space_1 g) ((2 * Real.pi * I) ^ lattice_pair_comparison g)⁻¹ *
      algebraMap ℂ (polynomial_index_space_1 g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ lattice_pair_comparison g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [frame_index, combine_polynomial_indices, blo_104, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (distinguished_polynomial_index g ^ (lattice_pair_comparison g + (2 * g + 3)) * (Matrix.of (frame_grid_index M f)).det) * key

theorem polynomial_matrix_bounds_scaled_frame (hM : 0 < M) (f : Frame g M) :
    polynomial_matrix_bounds M (height_exponent g) (genus_height_cutoff g) (bombieri_height_bound g) (((M : ℂ) ^ (2 * lattice_pair_comparison g)) • frame_index M f) := by
  classical
  rw [polynomial_index_determinant_formula hM f]
  have hn := upper_triangular_index_cardinality g
  have hE : ∀ s t, polynomial_matrix_bounds M 0 (2 ^ g) 2 (frame_grid_index M f s t) := fun s t =>
    (scaled_multiset_polynomial_degree hM (grid_index_multiset t) (f s)).mono le_rfl (by cases t <;> simp [grid_index_multiset])
  have hP : ∀ σ : Equiv.Perm (polynomial_grid g), polynomial_matrix_bounds M 0 ((2 ^ lattice_pair_comparison g * 2 ^ g) ^ (lattice_pair_comparison g + 1))
      ((lattice_pair_comparison g + 1) * (2 + lattice_pair_comparison g)) (∏ i, Matrix.of (frame_grid_index M f) (σ i) i) := fun σ => by
    have h := finite_theta_sum_bound hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (frame_grid_index M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : polynomial_matrix_bounds M 0 ((lattice_pair_comparison g + 1).factorial * (2 ^ lattice_pair_comparison g * 2 ^ g) ^ (lattice_pair_comparison g + 1))
      ((lattice_pair_comparison g + 1) * (2 + lattice_pair_comparison g)) (Matrix.of (frame_grid_index M f)).det := by
    rw [Matrix.det_apply]
    have h := polynomial_matrix_bounds_sum Finset.univ (fun _ => (2 ^ lattice_pair_comparison g * 2 ^ g) ^ (lattice_pair_comparison g + 1))
      (fun σ : Equiv.Perm (polynomial_grid g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (frame_grid_index M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).point_condition_zsmul (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((distinguished_index_polynomial_bounds (g := g) hM).pow hM (height_exponent g)).mul hM hD
  rw [hn, show 1 * height_exponent g + 0 = height_exponent g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ lattice_pair_comparison g * (2 ^ lattice_pair_comparison g * 1) ^ height_exponent g *
        ((lattice_pair_comparison g + 1).factorial * (2 ^ lattice_pair_comparison g * 2 ^ g) ^ (lattice_pair_comparison g + 1)) =
        (lattice_pair_comparison g + 1).factorial * 2 ^ (lattice_pair_comparison g + lattice_pair_comparison g * height_exponent g + (lattice_pair_comparison g + g) * (lattice_pair_comparison g + 1)) := by
      ring
    rw [h1, genus_height_cutoff]
    gcongr
    nlinarith [Nat.zero_le (lattice_pair_comparison g * height_exponent g), Nat.zero_le (g * height_exponent g), Nat.zero_le (lattice_pair_comparison g * g),
      Nat.zero_le (lattice_pair_comparison g * lattice_pair_comparison g)]
  · rw [bombieri_height_bound]
    nlinarith [Nat.zero_le (lattice_pair_comparison g * height_exponent g), Nat.zero_le (lattice_pair_comparison g * lattice_pair_comparison g)]

end w_arith.AbelianHeights_1.RankOneRootRelations
