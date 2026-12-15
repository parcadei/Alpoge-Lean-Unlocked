import P.ExistsFractionOfAdjoinEq_M14286
import P.SumPowLePower_M11139
import P.TrdegOfIndependentCoordinatePolynomial_M77941
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.MatrixSubmodule_3
open Matrix
theorem complex_span_matrix_criterion (hC : is_admissible_matrix.PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution) : is_admissible_matrix.complex_span_of_rational_vectors.bounded_rational_matrix_shift_to_common_kernel := by
  intro m n _ _ R₀ hB₀ β β'
  obtain ⟨e, h_le_6287, he⟩ := hC (m × n) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_6287
  have h_le_977 : Fintype.card m * Fintype.card n ≤ PolynomialMatrix_4.E 1 R₀ := (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  set s := Fintype.card m * Fintype.card n with hs
  refine ⟨(s + 4) * e, (PolynomialMatrix_4.con_101 (k := 2) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), ?_⟩
  clear β β' h_le_6287 h_le_977 hB₀
  intro X 𝒮 x hx hS
  choose hab E Z h_loc_1940 h_loc_16937 h_subset_72 using hS
  set N : ℕ := (s + 1) * (X + 1) ^ 3 with hN
  let A : 𝒮 → m × n → ℤ := fun i k => (E i.1 i.2 : ℤ) * i.1 k.1 k.2
  let B : 𝒮 → ℤ := fun i => Z i.1 i.2
  have twisted_real_part_cosine_bound : ∀ a (ha : a ∈ 𝒮), (E a ha : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * (x i j).re = Z a ha := by
    intro a ha
    have h := congrArg Complex.re (h_subset_72 a ha)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hNX : (N + 2) ^ e ≤ (X + 2) ^ ((s + 4) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc N + 2 ≤ (s + 2) * (X + 2) ^ 3 := by
          have h1 : (X + 1) ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 2 ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3 := Nat.mul_le_mul_left (s + 1) h1
          rw [hN]
          nlinarith
      _ ≤ (X + 2) ^ (s + 1) * (X + 2) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc s + 2 ≤ 2 ^ (s + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s + 1))
            _ ≤ (X + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = (X + 2) ^ (s + 4) := by rw [← pow_add]
  have h_loc_12064 : X * X ≤ N := by
    rw [hN]
    calc X * X ≤ (X + 1) ^ 3 := by nlinarith [Nat.zero_le X]
      _ ≤ (s + 1) * (X + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_2865 : s * (X * X * X) ≤ N := by
    rw [hN]
    apply Nat.mul_le_mul (Nat.le_succ s)
    calc X * X * X = X ^ 3 := by ring
      _ ≤ (X + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have noe_100 : ∀ i, |B i| ≤ N ∧ ∀ k, |A i k| ≤ N := by
    rintro ⟨a, ha⟩
    constructor
    · have hS1 : |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ ∑ i : m, ∑ j : n, (X : ℝ) * X := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have hai : |(a i j : ℝ)| ≤ (X : ℝ) := by exact_mod_cast hab a ha i j
        exact mul_le_mul hai (hx i j) (abs_nonneg _) (Nat.cast_nonneg _)
      have hS2 : ∑ i : m, ∑ j : n, (X : ℝ) * X = (s : ℝ) * (X * X) := by
        simp [Finset.sum_const, hs]; ring
      have hR : |(Z a ha : ℝ)| ≤ (N : ℝ) := by
        rw [← twisted_real_part_cosine_bound a ha, abs_mul, Nat.abs_cast]
        have hE : (E a ha : ℝ) ≤ X := by exact_mod_cast h_loc_16937 a ha
        calc (E a ha : ℝ) * |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ (X : ℝ) * ((s : ℝ) * (X * X)) := by
              rw [← hS2]; exact mul_le_mul hE hS1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((s * (X * X * X) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ N := by exact_mod_cast h_le_2865
      exact_mod_cast hR
    · intro k
      simp only [A, abs_mul, Nat.abs_cast]
      have h1 : (E a ha : ℤ) ≤ X := by exact_mod_cast h_loc_16937 a ha
      have h2 := hab a ha k.1 k.2
      calc (E a ha : ℤ) * |a k.1 k.2| ≤ (X : ℤ) * X :=
            mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ N := by exact_mod_cast h_loc_12064
  obtain ⟨exists_det_difference_representation, hme_100⟩ := he 𝒮 N A B noe_100
  obtain ⟨q, z', tan_101, hq, h_arg_5899, hz'⟩ := hme_100 ⟨fun k => (x k.1 k.2).re, by
    rintro ⟨a, ha⟩
    simp only [A, B, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast]
    rw [← twisted_real_part_cosine_bound a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring⟩
  let U : Submodule ℚ (Matrix m n ℚ) :=
    { carrier := {w | ∀ a ∈ 𝒮, ∑ i, ∑ j, (a i j : ℚ) * w i j = 0}
      add_mem' := by
        intro u v hu wed_100 a ha
        simp [mul_add, Finset.sum_add_distrib, hu a ha, wed_100 a ha]
      zero_mem' := by
        intro a ha
        simp
      smul_mem' := by
        intro c u hu a ha
        have h := hu a ha
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : ℚ) * (c * u i j) = c * ∑ i, ∑ j, (a i j : ℚ) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [h, mul_zero] }
  have h_subset_83 : ((N : ℤ) + 2) ^ e ≤ ((X : ℤ) + 2) ^ ((s + 4) * e) := by exact_mod_cast hNX
  have h_loc_18000 : is_admissible_matrix.finite_index_span_condition U ((X + 2) ^ ((s + 4) * e)) := by
    intro w hw
    let φ : (m × n → ℚ) →ₗ[ℚ] Matrix m n ℚ :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : (fun k : m × n => w k.1 k.2) ∈ Submodule.span ℚ
        {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧
          y = fun k => (z k : ℚ)} := by
      apply exists_det_difference_representation
      rintro ⟨a, ha⟩
      have h : ∑ i, ∑ j, (a i j : ℚ) * w i j = 0 := hw a ha
      simp only [A, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, h,
        mul_zero]
    have hφ : φ (fun k : m × n => w k.1 k.2) = w := by ext i j; rfl
    have h2 := Submodule.mem_map_of_mem (f := φ) hw'
    rw [← Submodule.span_image, hφ] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨y, ⟨z, hzb, h_loc_8439, rfl⟩, rfl⟩
    refine ⟨?_, Matrix.of fun i j => z (i, j), ?_, ?_⟩
    · intro a ha
      have h := h_loc_8439 ⟨a, ha⟩
      simp only [A, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (h_loc_1940 a ha).ne')
      have h'' := congrArg (Int.cast : ℤ → ℚ) h'
      push_cast at h''
      exact h''
    · intro i j
      have := hzb (i, j)
      simp only [Matrix.of_apply]
      push_cast
      exact this.trans h_subset_83
    · ext i j
      rfl
  refine ⟨q, fun i j => -z' (i, j), U, tan_101, hq.trans hNX, ?_, h_loc_18000, fun w => Iff.rfl, ?_, ?_⟩
  · intro i j
    rw [abs_neg]
    exact (h_arg_5899 (i, j)).trans h_subset_83
  · intro a ha
    have h1 := h_subset_72 a ha
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hz' ⟨a, ha⟩)
    simp only [A, B, Fintype.sum_prod_type] at h2
    push_cast at h2
    have hE : (E a ha : ℂ) ≠ 0 := by exact_mod_cast (h_loc_1940 a ha).ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast tan_101.ne'
    set S1 := ∑ i, ∑ j, (a i j : ℂ) * x i j with hS1
    set paired_coordinate_locus_1 := ∑ i, ∑ j, (a i j : ℂ) * (z' (i, j) : ℂ) with hS2
    have h2' : (E a ha : ℂ) * paired_coordinate_locus_1 = q * Z a ha := by
      rw [← h2, hS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsplit : ∑ i, ∑ j, (a i j : ℂ) * (x i j + ((-z' (i, j) : ℤ) : ℂ) / (q : ℂ)) = S1 - paired_coordinate_locus_1 / q := by
      rw [hS1, hS2, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    have key : (E a ha : ℂ) * (S1 - paired_coordinate_locus_1 / q) = 0 := by
      rw [mul_sub, ← mul_div_assoc, h1, h2']
      field_simp
      ring
    exact (mul_eq_zero.mp key).resolve_left hE
  · intro K _ _ w
    constructor
    · intro hw a ha
      refine Submodule.span_induction (p := fun w _ => ∑ i, ∑ j, (a i j : K) * w i j = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        have h : ∑ i, ∑ j, (a i j : ℚ) * u i j = 0 := hu a ha
        have h' := congrArg (Rat.cast : ℚ → K) h
        push_cast at h'
        simpa [Matrix.map_apply] using h'
      · simp
      · intro u v _ _ hu wed_100
        simp [mul_add, Finset.sum_add_distrib, hu, wed_100]
      · intro c u _ hu
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : K) * (c * u i j) = c * ∑ i, ∑ j, (a i j : K) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [hu, mul_zero]
    · intro hw
      classical
      let b := Module.Basis.ofVectorSpace ℚ K
      let T : Finset (Module.Basis.ofVectorSpaceIndex ℚ K) :=
        Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (b.repr (w i j)).support
      have hrep : ∀ i j, w i j = ∑ l ∈ T, b l * ((b.repr (w i j) l : ℚ) : K) := by
        intro i j
        have hsub : (b.repr (w i j)).support ⊆ T := by
          intro l hl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩⟩
        conv_lhs => rw [← b.linearCombination_repr (w i j)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun l (c : ℚ) => c • b l) (fun l _ => zero_smul ℚ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Rat.smul_def, mul_comm]
      let v : Module.Basis.ofVectorSpaceIndex ℚ K → Matrix m n ℚ := fun l => Matrix.of fun i j => b.repr (w i j) l
      have wed_100 : ∀ l, v l ∈ U := by
        intro l a ha
        have h0 : ∑ i, ∑ j, (a i j : ℚ) • w i j = 0 := by
          rw [← hw a ha]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
          push_cast
          rfl
        have h1 := congrArg (fun y => b.repr y l) h0
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
        simpa [v] using h1
      have exists_norm_reduction : w = ∑ l ∈ T, b l • (v l).map (Rat.cast : ℚ → K) := by
        ext i j
        rw [hrep i j, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [v]
      rw [exists_norm_reduction]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v l, wed_100 l, rfl⟩)
end is_admissible_matrix.MatrixSubmodule_3
end
section
namespace is_admissible_matrix.ColumnSpace
open Matrix is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.MatrixSubmodule_2 SiegelGeometry
theorem natural_submodule_condition (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (hA : is_admissible_matrix.complex_span_of_rational_vectors.bounded_rational_matrix_shift_to_common_kernel) : is_admissible_matrix.complex_span_of_rational_vectors.bounded_rational_tensor_realization := by
  intro g r m R₀ hB₀ β β' h_le_977
  obtain ⟨c, h_le_6287, hc⟩ := hA (power_series_order_ideal g) (Fin r) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_6287
  refine ⟨(m * r + 3 + 2 + m) * c, (PolynomialMatrix_4.con_101 (k := 4) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun τ hτ v ψ D X wed_100 hψ hE hR => ?_⟩
  clear β β' h_le_6287 h_le_977 hB₀
  have twisted_real_part_cosine_bound := fun b => weighted_matrix_eq_product_mul ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR twisted_real_part_cosine_bound
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : power_series_order_ideal g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, bracket_quadratic_form_le, map_zeta_ratio_inv_action, dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas, complex_submonoid, has_weierstrass_expansion⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = coordinate_block_matrix ψ D b i} (exists_nonzero_twisted_power_sum v) (fun i j => (wed_100 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨evr_100, e, a, e0, e1, e2⟩ := hb
      have spe_100 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (abs_weighted_entry_le ψ D b i (fun p => by exact_mod_cast evr_100 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((coordinate_block_matrix ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrix_weighted_sum_formula, twisted_real_part_cosine_bound, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [exists_nonzero_twisted_power_sum, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (sum_pow_le_power _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, block_weight_coefficient ψ D b w i = 0 := fun w => (matrix_inv_and_det_derivative_formulas w).trans
    ⟨fun h b hb i => (matrix_weighted_sum_formula ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrix_weighted_sum_formula ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, bracket_quadratic_form_le.trans hb, fun i j => (map_zeta_ratio_inv_action i j).trans (by exact_mod_cast hb), finite_index_span_condition_mono dedekind_valuation_condition_1 hb, fun a ha w hw => ?_,
    (has_weierstrass_expansion ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (exists_affine_fourth_power_repr g).2.2.2.1 (Set.range fun l => exists_derivation_over_algebraic_extension (ψ l))
    have h3 := (h1 a).1 (((exists_affine_fourth_power_repr g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension (ψ l)) = toR (exists_derivation_over_algebraic_extension (ψ l)) * -complex_of_rooted_direction_system τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [weighted_matrix_mul_right ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := complex_submonoid a ha
    have h2 : ∀ i j, (v + exists_positive_trace_ratio (projective_realization_bound q z)) i j = v i j + z i j / q := fun i j => by
      simp [exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
    simp only [exists_nonzero_twisted_power_sum, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, is_compatible_lie_extension, n, hn⟩ := exists_common_positive_denominator_2 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := exists_common_positive_denominator_2 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (twisted_real_part_cosine_bound n i).symm.trans (matrix_sum_change_of_basis ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, block_weight_coefficient ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [block_weight_coefficient]
      | add _ _ _ _ p p' => rw [weighted_matrix_add_left, p, p', add_zero]
      | smul _ _ _ p => rw [matrix_smul_apply, p, mul_zero]
    have h3 := h2 _ hs
    rw [matrix_smul_apply, matrix_sum_change_of_basis ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne') (Nat.cast_ne_zero.2 P0))
end is_admissible_matrix.ColumnSpace
end
section
namespace is_admissible_matrix.MatrixSubmodule_2
open Matrix is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (OrthogonalMatrixSplitting)
theorem integer_submodule_condition (hA : is_admissible_matrix.complex_span_of_rational_vectors.bounded_rational_matrix_shift_to_common_kernel) : is_admissible_matrix.complex_span_of_rational_vectors.arithmetic_matrix_compatibility := by
  intro g r R₀ hB₀ β β'
  obtain ⟨isa_101, h_le_6287, h_loc_24499⟩ := hA (Fin r) (Fin r) _ (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_6287
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (power_series_order_ideal g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * isa_101) * isa_101 + k₁ * isa_101 := ⟨_, rfl⟩
  refine ⟨c, PolynomialMatrix_4.con_101 (k := 4) hB₀ (by rw [hc, hk₁, hm₀]; repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)), ?_⟩
  clear β β' h_le_6287 hB₀
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_le_1846 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : is_admissible_matrix.is_projective_tensor_power g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = integral_tensor_pairing B B') ∨
      ∃ i j, a = is_term_fintype_sum i j}
  have h_loc_5334 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have blo_104 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := abs_symplectic_entry_le_one_2
      have h1 := abs_mul_entry_le (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abs_mul_entry_le B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) blo_104) hB i j
      have h2 := abs_mul_entry_le (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abs_mul_entry_le Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) blo_104) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, integral_tensor_pairing, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact abs_index_term_le i' j' i j (by exact_mod_cast h_le_1846)
  obtain ⟨-, -, W, -, -, -, h_arg_8455, hW, -, -⟩ := h_loc_24499 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_loc_5334 a ha, 1, 0, one_pos, h_le_1846, by simp⟩
  have h_loc_14619 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → tensor_subspace_condition χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_skew_coeff_mul] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : is_admissible_matrix.is_projective_tensor_power g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * bilinear_operation_bound w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← map_bilinear_operation_rat, trace_mul_eq_sum _ hsym]
      have h := hχ' (integral_tensor_pairing B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_eq_zero_on_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, hlo_136⟩ := pro_100 W h_arg_8455
  have h_loc_5950 : ∀ l, (χ l).IsSymm := fun l => (h_loc_14619 _ (hχ l).1).1
  have h_le_8360 : (X₁ + 2) ^ isa_101 ≤ (X + 2) ^ (k₁ * isa_101) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ isa_101
    rw [hX₁, hk₁]; exact uniform_polynomial_relations m₀ X
  refine ⟨χ, fun l => ⟨h_loc_14619 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ isa_101 ≤ (X + 2) ^ c :=
      h_le_8360.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ isa_101 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_loc_24771 hs hXY hsY lattice_period_condition_holds
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ isa_101 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_le_4463 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_le_3778 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = is_term_fintype_sum i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_smul_entry_le b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact abs_index_term_le i' j' i j (by exact_mod_cast h_le_4463)
  have h_loc_16074 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, h_loc_23350, h_loc_7203⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_le_5655 : e ≤ Y := by exact_mod_cast h_loc_23350
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_le_5655 h_loc_24771
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_loc_7203 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [weighted_matrix_sum_linear, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [trace_mul_eq_sum _ (h_loc_5950 l)]
        ring
    · exact ⟨1, 0, one_pos, h_le_4463, by rw [sum_skew_coeff_mul, symm_apply_1 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_arg_8703, hL, log_height_le_of_size_bound, hK⟩ := h_loc_24499 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_le_3778)) (fun A hA => ⟨hS A hA, h_loc_16074 A hA⟩)
  have h_le_786 : (X₂ + 2) ^ isa_101 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_loc_9699 : N₁ ≤ (Y + 2) ^ (k₁ * isa_101) := by
      rw [hN₁]; exact h_le_8360.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * isa_101) := by
      rw [pow_add, hX₂]
      exact (add_two_pow_le_pow (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_loc_9699)
    calc (X₂ + 2) ^ isa_101 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * isa_101)) ^ isa_101 := Nat.pow_le_pow_left h1 isa_101
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * isa_101) * isa_101) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have tan_101 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_loc_25055 : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_le_of_size_bound (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_skew_coeff_mul (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [symm_apply_1 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' tan_101] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_le_786, fun i j => (hzb i j).trans (by exact_mod_cast h_le_786),
    finite_index_span_condition_mono h_arg_8703 h_le_786, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [projective_realization_bound, Matrix.smul_apply, Matrix.map_apply, h_loc_25055 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (is_term_fintype_sum i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_skew_coeff_mul] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [weighted_matrix_sum_linear]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← trace_mul_eq_sum _ (h_loc_5950 l), (h_loc_14619 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_skew_coeff_mul, symm_apply_1 (transpose_bilinear_operation w w') i j, sub_self]
  · have exists_uniform_residue_bound : ∀ i j, (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (projective_realization_bound q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [exists_uniform_residue_bound]
    exact log_height_le_of_size_bound a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← map_bilinear_operation_rat, trace_mul_eq_sum _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_skew_coeff_mul]; simp only [Matrix.map_apply]; rw [symm_apply_1 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hlo_136 hW')
    obtain ⟨N, hN, m, hm⟩ := exists_common_denominator_of_transcendental t
    have h_loc_23821 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_loc_576 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h_loc_23821 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => trace_mul_eq_sum _ (h_loc_5950 l) s
      simp only [e1]
      rw [← weighted_matrix_sum_linear m χ s, ← hβ, trace_mul_eq_sum _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_loc_576 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := lattice_period_condition_holds m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, h_loc_23350, h_loc_7203⟩ := hx
          rw [← weighted_matrix_sum_linear x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, h_loc_23350, h_loc_7203⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← weighted_matrix_sum_linear m χ S'] at hz
    simp only [h_loc_576 ℚ] at hz
    rw [trace_mul_eq_sum _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
end is_admissible_matrix.MatrixSubmodule_2
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix SiegelGeometry
theorem exists_uniform_matrix_size_bound (exists_bounded_integral_solution : PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution) (κ : Type) [Fintype κ] (k : ℕ) {R₀ : ℕ} (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (β : Fintype.card κ ≤ R₀) (β' : k ≤ R₀) : ∃ c, c ≤ PolynomialMatrix_4.E 2 R₀ ∧ ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), rational_matrix_size_bound X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, h_le_6287, he⟩ := exists_bounded_integral_solution κ R₀ hB₀ β
  refine ⟨(k + 2) * e, (PolynomialMatrix_4.con_101 (k := 1) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun ε X A hA x hx => ?_⟩
  clear β β' h_le_6287 hB₀
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have abv_100 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
theorem tensor_submodule_bound (exists_bounded_integral_solution : PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution) (g r : ℕ) {R₀ : ℕ} (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (h_ne_zero_720 : g ≤ R₀) (β' : r ≤ R₀) : ∃ c, c ≤ PolynomialMatrix_4.E 4 R₀ ∧ ∀ (𝔩 : Submodule ℚ (upper_half_plane_relation g ℚ)) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (X : ℕ),
    finite_index_span_condition 𝔩 X → finite_index_span_condition U X → ∀ a ∈ 𝔩, PlaceSpecialization a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ PlaceSpecialization a ∧ ∀ w ∈ U, a * w ∈ U) ∧ rational_matrix_size_bound X c a} := by
  obtain ⟨c, h_le_6287, hc⟩ := exists_uniform_matrix_size_bound exists_bounded_integral_solution (Fin (Module.finrank ℚ (upper_half_plane_relation g ℚ)) ⊕
    Fin (Module.finrank ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) × Fin (Module.finrank ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ))) (Fintype.card (power_series_order_ideal g) + 3) (hB₀.E 1) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))) (PolynomialMatrix_4.con_101 (k := 0) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq)))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_6287
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (upper_half_plane_relation g ℚ))) + (c + 1), (PolynomialMatrix_4.con_101 (k := 3) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  clear h_ne_zero_720 β' h_le_6287 hB₀
  obtain ⟨β, hβ, hβ'⟩ := exists_bounded_spanning_family h1
  obtain ⟨ω, hω, h_loc_10146⟩ := exists_bounded_spanning_family h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_loc_10146 _ (h4 _ (hω j).1)
  have hA := exists_integral_multiplication_coordinates β ω
  refine map_span_mem_1 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (exists_uniform_cone_exponent β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, abv_100⟩
    obtain ⟨h7, h_loc_9582⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, rational_matrix_size_bound.pol_100 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_loc_10146 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h_loc_9582]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_loc_102, e⟩ := abv_100 (.inl i)
      exact e ▸ rational_matrix_size_bound.smul h_loc_102 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).add ((rational_matrix_size_bound.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact rational_matrix_size_bound.exists_bounded_local_ideal_expansion p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.exi_106.mono (by omega) _ _, rational_matrix_size_bound.exists_bounded_local_ideal_expansion p q]
theorem submodule_bound_of_analytic_map (exists_bounded_integral_solution : PointedDifferentialAlgebra.bounded_integer_kernel_span_and_scaled_solution) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) : number_field_matrix_condition_40 := by
  intro g r R₀ hB₀ β β'
  obtain ⟨c, h_le_6287, hc⟩ := tensor_submodule_bound exists_bounded_integral_solution g r hB₀ β β'
  refine ⟨Fintype.card (power_series_order_ideal (g + r)) + (Fintype.card (power_series_order_ideal (g + r)) + (2 * Fintype.card (power_series_order_ideal g) + 7 + (Fintype.card (power_series_order_ideal g) + c + 1)) +
    (2 * Fintype.card (power_series_order_ideal g) + 7)), (PolynomialMatrix_4.con_101 (k := 4) hB₀ (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun | apply PolynomialMatrix_4.Le.exists_fraction_of_adjoin_eq))), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 _ h A hA => ?_⟩
  clear β β' h_le_6287 hB₀
  have g1 := rational_matrix_size_bound.rel_index_bound_and_finite_cover h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156
  have g2 := rational_matrix_size_bound.rel_index_bound_and_finite_cover (v := -v₀) (s := -s₀) h5 abv_100 h7 h_loc_9582 (by simpa using h_loc_102) (by simpa using hlo_156)
  have e1 : rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) * rel_index_bound_and_finite_cover 1 (projective_realization_bound q (-v₀)) (projective_realization_bound q' (-s₀)) = 1 := by
    rw [(((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((dot_product_singleton_words g r).1 ℚ).2.1]
    simp [projective_realization_neg, bilinear_operation_bound]
  rw [inv_eq_right_inv e1] at h
  generalize rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) = G at *
  generalize rel_index_bound_and_finite_cover 1 (projective_realization_bound q (-v₀)) (projective_realization_bound q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (upper_half_plane_relation (g + r) ℚ)) = W
  clear h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 exists_bounded_integral_solution dot_product_singleton_words
  have lin : ∀ (t t' u : ℚ) a a' (v v' : is_admissible_matrix.is_projective_tensor_power g r ℚ) S S', G' * bounded_aeval_of_common_denominator t a v S * G + u • (G' * bounded_aeval_of_common_denominator t' a' v' S' * G) =
      G' * bounded_aeval_of_common_denominator (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : upper_half_plane_relation g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ PlaceSpecialization a ∧ ∀ w ∈ U, a * w ∈ U) → rational_matrix_size_bound X c a → rational_matrix_size_bound X 1 v →
      rational_matrix_size_bound X 1 S → G' * bounded_aeval_of_common_denominator (t : ℚ) a v S * G ∈ W := fun t a v wed_100 S hS ht ha evr_100 blm_100 def_100 => by
    have par_102 : rational_matrix_size_bound X (Fintype.card (power_series_order_ideal g) + c + 1) ((1 : ℚ) • bounded_aeval_of_common_denominator (t : ℚ) a v S) := by
      refine rational_matrix_size_bound.eval_sum_elim_eq_algebra_map_mul 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [evr_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), blm_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (blm_100.trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), def_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (rational_matrix_size_bound.smul (a := 0) ht rational_matrix_size_bound.tendsto_of_flat_valuation_transfer).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (rational_matrix_size_bound.smul (a := 0) ht rational_matrix_size_bound.tendsto_of_flat_valuation_transfer).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B auxiliary_height_bound polynomial_matrix_data_1 using (g2.mul par_102).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at polynomial_matrix_data_1
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, wed_100, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast auxiliary_height_bound i j, Matrix.ext polynomial_matrix_data_1⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : upper_half_plane_relation g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ PlaceSpecialization (0 : upper_half_plane_relation g ℚ) ∧ ∀ w ∈ U, (0 : upper_half_plane_relation g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [PlaceSpecialization], fun w _ => by simp⟩
  obtain ⟨t, a, v, wed_100, S, hS, e, p1, ⟨b, hb, p2⟩, projection_eq_of_bracket_eq_zero⟩ := (h A).1 hA
  have tez_100 := map_span_mem_1 W (fun a => G' * bounded_aeval_of_common_denominator 0 a (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 projection_eq_of_bracket_eq_zero)
  have twm_100 := map_span_mem_1 W (fun v => G' * bounded_aeval_of_common_denominator 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion (rational_matrix_size_bound.int hB) rational_matrix_size_bound.exists_bounded_local_ideal_expansion) v (h3 wed_100)
  have analytic_tensor_entry := map_span_mem_1 W (fun S => G' * bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion (rational_matrix_size_bound.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem tez_100 (W.smul_mem 1 twm_100)) (W.smul_mem 1 analytic_tensor_entry))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this
end is_admissible_matrix.complex_span_of_rational_vectors
end
