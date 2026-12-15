import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)

open Metric

def matrix_vector_value {m : ℕ} (Q : transform_compatible m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def real_of_integer_vector {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def matrix_coordinate_vector_1 {m : ℕ} (P : transform_compatible m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def realify_transform {m : ℕ} (P : transform_compatible m ℤ) : transform_compatible m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem realify_mul_vec {m : ℕ} (P : transform_compatible m ℤ) (a : Fin m → ℤ) :
    real_of_integer_vector (P *ᵥ a) = realify_transform P *ᵥ real_of_integer_vector a := by
  ext k
  simp [real_of_integer_vector, realify_transform, Matrix.mulVec, dotProduct]

theorem matrix_vector_value_congruence {m : ℕ} (Q A : transform_compatible m ℝ) (v : Fin m → ℝ) :
    matrix_vector_value (Aᵀ * Q * A) v = matrix_vector_value Q (A *ᵥ v) := by
  simp only [matrix_vector_value, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem column_mul_eq_mul_vec {m : ℕ} (A B : transform_compatible m ℤ) (j : Fin m) : matrix_coordinate_vector_1 (A * B) j = A *ᵥ matrix_coordinate_vector_1 B j := by
  ext k
  simp [matrix_coordinate_vector_1, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem det_is_unit {m : ℕ} (P : matrix_transformation_group m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem det_realify_transform {m : ℕ} (P : transform_compatible m ℤ) : (realify_transform P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [realify_transform] using h.symm

theorem realify_det_sq_eq_one {m : ℕ} (P : matrix_transformation_group m) : (realify_transform P.1).det ^ 2 = 1 := by
  rw [det_realify_transform]
  rcases Int.isUnit_iff.mp (det_is_unit P) with h1 | h1 <;> simp [h1]

theorem det_eq_corner_mul_minor {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem quadratic_form_eq_double_sum {m : ℕ} (Q : transform_compatible m ℝ) : matrix_vector_value Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [matrix_vector_value, dotProduct, Matrix.mulVec]

theorem pos_def_quadratic_lower_bound {m : ℕ} (Q : transform_compatible m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ matrix_vector_value Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, matrix_vector_value]
  · have hcont : Continuous (matrix_vector_value Q) := by
      rw [quadratic_form_eq_double_sum]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, stable_subspace_of_commuting_span⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < matrix_vector_value Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [matrix_vector_value] using this
    refine ⟨matrix_vector_value Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | wed_100
    · simp [matrix_vector_value]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr wed_100
      set w := ‖v‖⁻¹ • v with h_arg_482
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : matrix_vector_value Q u ≤ matrix_vector_value Q w := stable_subspace_of_commuting_span hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : matrix_vector_value Q v = ‖v‖ ^ 2 * matrix_vector_value Q w := by
        conv_lhs => rw [hvw]
        simp only [matrix_vector_value, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem finite_integer_sublevel_set {m : ℕ} (Q : transform_compatible m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | matrix_vector_value Q (real_of_integer_vector a) ≤ R}.Finite := by
  obtain ⟨c, hc, co_mul_vec_eq_map_of_real_mul_vec⟩ := pos_def_quadratic_lower_bound Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : matrix_vector_value Q (real_of_integer_vector a) ≤ R := ha
  have hn : ‖real_of_integer_vector a‖ ≤ N := by
    have h1 : c * ‖real_of_integer_vector a‖ ^ 2 ≤ |R| := (co_mul_vec_eq_map_of_real_mul_vec _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖real_of_integer_vector a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖real_of_integer_vector a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (real_of_integer_vector a) k).trans hn
    simpa [real_of_integer_vector, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem transformed_diagonal_eq_column_form {m : ℕ} (Q : transform_compatible (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : matrix_transformation_group (m + 1), ∀ P : matrix_transformation_group (m + 1), ∀ i,
    matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 P₀.1 0)) ≤ matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => matrix_vector_value Q (real_of_integer_vector a)
  let R := f (matrix_coordinate_vector_1 (1 : matrix_transformation_group (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : matrix_transformation_group (m + 1), ∃ i, matrix_coordinate_vector_1 P.1 i = a}
  have hT : T.Finite := (finite_integer_sublevel_set Q hQ R).subset Set.inter_subset_left
  have eva_108 : T.Nonempty := ⟨matrix_coordinate_vector_1 (1 : matrix_transformation_group (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨h_mem_925, P₁, i₁, hP₁⟩, stable_subspace_of_commuting_span⟩ := Set.exists_min_image T f hT eva_108
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (det_is_unit P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : matrix_coordinate_vector_1 (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [matrix_coordinate_vector_1, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (matrix_coordinate_vector_1 P.1 i) ≤ R
  · exact stable_subspace_of_commuting_span _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact h_mem_925.trans h.le

theorem column_form_le_scaled_det : ∀ m : ℕ, ∀ Q : transform_compatible m ℝ, Q.PosDef →
    ∃ P : matrix_transformation_group m, ∏ i, matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := transformed_diagonal_eq_column_form Q hQ
    set A := realify_transform P₀.1 with hA
    have h_loc_504 : IsUnit A.det := by
      rw [hA, det_realify_transform]
      rcases Int.isUnit_iff.mp (det_is_unit P₀) with h1 | h1 <;> simp [h1]
    have h_loc_9562 : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr h_loc_504)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have h_loc_24241 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same h_loc_9562
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := h_loc_24241.isHermitian.apply i j
      simpa using this.symm
    have h_lt_58 : ∀ v, v ≠ 0 → 0 < matrix_vector_value Q₁ v := fun v wed_100 => by
      have := h_loc_24241.dotProduct_mulVec_pos wed_100
      simpa [matrix_vector_value] using this
    have h_le_7848 : ∀ v, 0 ≤ matrix_vector_value Q₁ v := fun v => by
      have := h_loc_24241.posSemidef.dotProduct_mulVec_nonneg v
      simpa [matrix_vector_value] using this
    set l := Q₁ 0 0 with hl
    have h_loc_11463 : l = matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 P₀.1 0)) := by
      have e0 : real_of_integer_vector (matrix_coordinate_vector_1 P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [real_of_integer_vector, matrix_coordinate_vector_1, A, realify_transform]
      rw [e0, ← matrix_vector_value_congruence]
      simp [matrix_vector_value, Q₁, l]
    have h_loc_9606 : 0 < l := h_loc_24241.diag_pos
    set Q' : transform_compatible m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have local_valuation_transfer_of_variable_family : ∀ (t : ℝ) (w : Fin m → ℝ), matrix_vector_value Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + matrix_vector_value Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have combine_arithmetic_bounds : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [combine_arithmetic_bounds, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrix_vector_value, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_loc_22221 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_loc_22599 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_loc_22221 fun w hw => ?_
      have eva_108 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_lt_58 _ eva_108
      rw [local_valuation_transfer_of_variable_family] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrix_vector_value] using h1
    have h_le_8142 : ∀ v, 0 ≤ matrix_vector_value Q' v := fun v => by
      have := h_loc_22599.posSemidef.dotProduct_mulVec_nonneg v
      simpa [matrix_vector_value] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have dif_105 : Q.det = l * Q'.det := by
      have h_loc_5143 : Q₁.det = Q.det := by
        have hsq := realify_det_sq_eq_one P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : transform_compatible (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, det_eq_corner_mul_minor _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have h_le_784 : (E * Q₁).det = l * Q'.det := by
        rw [det_eq_corner_mul_minor]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← h_loc_5143, ← h_le_784, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' h_loc_22599
    set r : Fin m → ℤ := fun j => round (-(β (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j)))) with hr
    let B : transform_compatible (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have h_le_2249 : IsUnit B.det := by
      rw [det_eq_corner_mul_minor B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using det_is_unit P'
    let rational_matrix_prime_condition : matrix_transformation_group (m + 1) := Matrix.nonsingInvUnit B h_le_2249
    refine ⟨P₀ * rational_matrix_prime_condition, ?_⟩
    have hcol : ∀ j, matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 (P₀ * rational_matrix_prime_condition).1 j)) = matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B j)) := by
      intro j
      show matrix_vector_value Q (real_of_integer_vector (matrix_coordinate_vector_1 (P₀.1 * B) j)) = _
      rw [column_mul_eq_mul_vec, realify_mul_vec, hQ₁, matrix_vector_value_congruence]
    have hei_109 : ∀ j, l ≤ matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B j)) := fun j => by
      rw [← hcol, h_loc_11463]
      exact hP₀ _ j
    have hc0 : matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B 0)) = l := by
      have e : real_of_integer_vector (matrix_coordinate_vector_1 B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, real_of_integer_vector, matrix_coordinate_vector_1]
      rw [e, local_valuation_transfer_of_variable_family]
      simp [hβ, matrix_vector_value]
    have hcs : ∀ j, matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B j.succ)) =
        l * ((r j : ℝ) + β (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))) ^ 2 + matrix_vector_value Q' (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j)) := by
      intro j
      have e : real_of_integer_vector (matrix_coordinate_vector_1 B j.succ) = Fin.cons (r j : ℝ) (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, real_of_integer_vector, matrix_coordinate_vector_1]
      rw [e, local_valuation_transfer_of_variable_family]
    have hb : ∀ j, matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B j.succ)) ≤ 2 * matrix_vector_value Q' (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have h_le_1065 : ((r j : ℝ) + β (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := hei_109 j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left h_le_1065 h_loc_9606.le
      have h4 := h_le_8142 (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have ten_101 : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h_loc_1879 := h_loc_22599.det_pos
    calc l * ∏ j : Fin m, matrix_vector_value Q₁ (real_of_integer_vector (matrix_coordinate_vector_1 B j.succ))
        ≤ l * ∏ j : Fin m, (2 * matrix_vector_value Q' (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ h_loc_9606.le
          exact Finset.prod_le_prod₀ (fun j _ => h_le_7848 _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, matrix_vector_value Q' (real_of_integer_vector (matrix_coordinate_vector_1 P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [dif_105]

theorem presentation_dimension_pos (D : IsHypersurfacePresentation) (hS : valuative_differential_condition D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem metric_matrix_positive_definite (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : (D.exists_exponential_summability y).PosDef := by
  have h1 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset (homogeneous_system_of_integral_extension D.L) D.y₀ hy
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem abs_det_eq_integral_abs_det (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    (D.exists_exponential_summability y).det = |(((scaled_mul_mem_filtration D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (metric_matrix_positive_definite D hy).det_pos
  have h1 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset (homogeneous_system_of_integral_extension D.L) D.y₀ hy
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have matrix_differential_eq : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [matrix_differential_eq, add_neg_cancel, smul_zero, add_zero]
  have h_loc_24193 : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have h_loc_14178 : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [h_loc_24193] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : scaled_mul_mem_filtration D.L ℝ = realify_transform (scaled_mul_mem_filtration D.L ℤ) := by
    ext i j
    simp [scaled_mul_mem_filtration, realify_transform]
  rw [← abs_of_pos hpos]
  show |(-(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h_loc_14178,
    mul_one, hK, det_realify_transform]

theorem factor_mul_lower_pow_le_prod {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem integer_vector_roundtrip {m : ℕ} (a : Fin m → ℤ) : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = real_of_integer_vector a := by
  ext k
  simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, real_of_integer_vector]

theorem transposed_row_height_le (N : ℕ) (D : IsHypersurfacePresentation) (X : ℕ) (hn : D.n ≤ N) (hS : valuative_differential_condition D) (hX : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : complex_coordinate_condition D.n ℝ) (hT : WronskianValuationBounds D Z y) :
      ∃ P : matrix_transformation_group D.n, ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, h_loc_3150⟩ := hT
  have hQ := metric_matrix_positive_definite D hy
  obtain ⟨P, hP⟩ := column_form_le_scaled_det D.n (D.exists_exponential_summability y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := presentation_dimension_pos D hS
  have e : ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i))) = matrix_vector_value (D.exists_exponential_summability y) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) := by
    intro i
    rw [integer_vector_roundtrip]
    rfl
  have h_loc_6734 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * matrix_vector_value (D.exists_exponential_summability y) (real_of_integer_vector a) := by
    intro a ha
    have := h_loc_3150 a ha
    rw [integer_vector_roundtrip] at this
    exact this
  have int_109 : (1 : ℝ) ≤ Z := by
    have eva_108 : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := h_loc_6734 _ eva_108
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have h_lt_305 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, matrix_coordinate_vector_1 P.1 i ≠ 0 := by
    intro i h
    have hc : matrix_coordinate_vector_1 P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [matrix_coordinate_vector_1, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have hei_109 : ∀ i, 1 / (Z : ℝ) ≤ matrix_vector_value (D.exists_exponential_summability y) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) := by
    intro i
    rw [div_le_iff₀ h_lt_305]
    have := h_loc_6734 _ (hcol i)
    linarith
  have dif_105 : (D.exists_exponential_summability y).det ≤ X := by
    rw [abs_det_eq_integral_abs_det D hy]
    have : |(((scaled_mul_mem_filtration D.L ℤ).det : ℤ) : ℝ)| = ((|(scaled_mul_mem_filtration D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (factor_mul_lower_pow_le_prod _ (by positivity) hei_109 i).trans
    (hP.trans (mul_le_mul_of_nonneg_left dif_105 (by positivity)))
  rw [e]
  set q := matrix_vector_value (D.exists_exponential_summability y) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have h_lt_49 : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb h_lt_49.le
    rwa [mul_assoc, inv_mul_cancel₀ h_lt_49.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h_le_6741 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have h_le_452 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact h_le_6741
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem transpose_coordinate_bound (N : ℕ) : ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) (X : ℕ), D.n ≤ N → valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : complex_coordinate_condition D.n ℝ), WronskianValuationBounds D Z y →
      ∃ P : matrix_transformation_group D.n, ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => transposed_row_height_le N D X hn hS hX Z y hT⟩

def hypersurface_coordinate_transform (D : IsHypersurfacePresentation) (i : Fin D.n) : transform_compatible D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def coordinate_pairing_1 (D : IsHypersurfacePresentation) (a b : complex_coordinate_condition D.n ℝ) : ℝ := a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b

theorem adjoint_eq_sum_basis (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) : ad D.L ℝ x = ∑ i, x i • hypersurface_coordinate_transform D i := rfl

theorem basis_commutator_eq_sum (D : IsHypersurfacePresentation) (i j : Fin D.n) :
    hypersurface_coordinate_transform D i * hypersurface_coordinate_transform D j - hypersurface_coordinate_transform D j * hypersurface_coordinate_transform D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • hypersurface_coordinate_transform D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [hypersurface_coordinate_transform, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem real_ad_bracket (D : IsHypersurfacePresentation) (v w : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (hypersurface_coordinate_transform D i * hypersurface_coordinate_transform D j) := by
    rw [adjoint_eq_sum_basis, adjoint_eq_sum_basis, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (hypersurface_coordinate_transform D j * hypersurface_coordinate_transform D i) := by
    rw [adjoint_eq_sum_basis, adjoint_eq_sum_basis, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have spe_100 : ∑ i, ∑ j, (v i * w j) • (hypersurface_coordinate_transform D i * hypersurface_coordinate_transform D j - hypersurface_coordinate_transform D j * hypersurface_coordinate_transform D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • hypersurface_coordinate_transform D k := by
    simp only [basis_commutator_eq_sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [spe_100, adjoint_eq_sum_basis]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, adjoint_eq_sum_basis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hypersurface_coordinate_transform,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem coordinate_pairing_eq_trace (D : IsHypersurfacePresentation) (a b : complex_coordinate_condition D.n ℝ) : coordinate_pairing_1 D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [adjoint_eq_sum_basis, adjoint_eq_sum_basis, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [coordinate_pairing_1, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (scaled_mul_mem_filtration D.L ℝ) i j = (hypersurface_coordinate_transform D i * hypersurface_coordinate_transform D j).trace := by
    simp only [scaled_mul_mem_filtration, Matrix.of_apply, hypersurface_coordinate_transform, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem coordinate_pairing_comm (D : IsHypersurfacePresentation) (a b : complex_coordinate_condition D.n ℝ) : coordinate_pairing_1 D a b = coordinate_pairing_1 D b a := by
  rw [coordinate_pairing_eq_trace, coordinate_pairing_eq_trace, Matrix.trace_mul_comm]

theorem pairing_ad_skew (D : IsHypersurfacePresentation) (v a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_1 D (ad D.L ℝ v *ᵥ a) b = -coordinate_pairing_1 D a (ad D.L ℝ v *ᵥ b) := by
  rw [coordinate_pairing_eq_trace, coordinate_pairing_eq_trace, real_ad_bracket, real_ad_bracket]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem ad_add_2 (D : IsHypersurfacePresentation) (x z : complex_coordinate_condition D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [adjoint_eq_sum_basis, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem real_ad_sub (D : IsHypersurfacePresentation) (x z : complex_coordinate_condition D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [adjoint_eq_sum_basis, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_apply_antisymm (D : IsHypersurfacePresentation) (x z : complex_coordinate_condition D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [adjoint_eq_sum_basis, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, hypersurface_coordinate_transform, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem ad_mul_vec_leibniz (D : IsHypersurfacePresentation) (y u w : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [real_ad_bracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def hypersurface_matrix (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem ad_cube_eq_neg_1 (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset (homogeneous_system_of_integral_extension D.L) D.y₀ hy
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem hypersurface_matrix_sq_eq_one (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : hypersurface_matrix D y * hypersurface_matrix D y = 1 := by
  have h3 := ad_cube_eq_neg_1 D hy
  set A := ad D.L ℝ y
  have matrix_differential_eq : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc hypersurface_matrix D y * hypersurface_matrix D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [hypersurface_matrix, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [matrix_differential_eq, add_neg_cancel, smul_zero, add_zero]

theorem hypersurface_matrix_skew_identity (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * hypersurface_matrix D y) := rfl

theorem ad_cube_apply_eq_neg (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← ad_cube_eq_neg_1 D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem ad_neg_1 (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [adjoint_eq_sum_basis, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_smul_4 (D : IsHypersurfacePresentation) (t : ℝ) (x : complex_coordinate_condition D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [adjoint_eq_sum_basis, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem iterated_ad_bracket_sum_eq_zero (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (u w : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => ad_mul_vec_leibniz D y a b
  have curve_point_vanishing_of_fiber_hypotheses := ad_cube_apply_eq_neg D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have spe_100 := d u (ad D.L ℝ y *ᵥ w)
  have finite_prime_condition_of_max_valuation_diff := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have integral_polynomial_hypothesis_of_aux_conditions := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have eval_zero_combination_eq_sq := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have h_loc_18478 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, spe_100]
    module
  have h_loc_6224 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [h_loc_18478, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq]
    module
  have h := curve_point_vanishing_of_fiber_hypotheses (ad D.L ℝ u *ᵥ w)
  rw [h_loc_6224, e1, curve_point_vanishing_of_fiber_hypotheses u, curve_point_vanishing_of_fiber_hypotheses w, ad_neg_1, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have h_loc_24669 := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using h_loc_24669

theorem double_ad_bracket_identity (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (u w : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := iterated_ad_bracket_sum_eq_zero D hy (ad D.L ℝ y *ᵥ u) w
  rw [ad_cube_apply_eq_neg D hy, ad_neg_1, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem smul_matrix_mul_vec_1 {m : ℕ} (t : ℝ) (M : transform_compatible m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem hypersurface_mul_vec_eq (D : IsHypersurfacePresentation) (y z : complex_coordinate_condition D.n ℝ) :
    hypersurface_matrix D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [hypersurface_matrix, Matrix.add_mulVec, Matrix.one_mulVec, smul_matrix_mul_vec_1, pow_two, ← Matrix.mulVec_mulVec]

theorem ad_bracket_binomial_expansion (D : IsHypersurfacePresentation) (y u w : complex_coordinate_condition D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [ad_mul_vec_leibniz D y u w, Matrix.mulVec_add, ad_mul_vec_leibniz D y (ad D.L ℝ y *ᵥ u) w, ad_mul_vec_leibniz D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem hypersurface_matrix_preserves_bracket (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (u w : complex_coordinate_condition D.n ℝ) :
    hypersurface_matrix D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (hypersurface_matrix D y *ᵥ u) *ᵥ (hypersurface_matrix D y *ᵥ w) := by
  rw [hypersurface_mul_vec_eq, hypersurface_mul_vec_eq, hypersurface_mul_vec_eq, ad_bracket_binomial_expansion, ad_add_2, ad_smul_4, Matrix.add_mulVec, smul_matrix_mul_vec_1, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← double_ad_bracket_identity D hy]
  module

theorem ad_hypersurface_conjugation (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) :
    ad D.L ℝ (hypersurface_matrix D y *ᵥ v) = hypersurface_matrix D y * ad D.L ℝ v * hypersurface_matrix D y := by
  have H : ∀ w, (hypersurface_matrix D y * ad D.L ℝ v * hypersurface_matrix D y) *ᵥ w = ad D.L ℝ (hypersurface_matrix D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hypersurface_matrix_preserves_bracket D hy, Matrix.mulVec_mulVec w (hypersurface_matrix D y) (hypersurface_matrix D y),
      hypersurface_matrix_sq_eq_one D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem hypersurface_matrix_preserves_pairing (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_1 D (hypersurface_matrix D y *ᵥ a) (hypersurface_matrix D y *ᵥ b) = coordinate_pairing_1 D a b := by
  rw [coordinate_pairing_eq_trace, coordinate_pairing_eq_trace, ad_hypersurface_conjugation D hy, ad_hypersurface_conjugation D hy]
  have hθ := hypersurface_matrix_sq_eq_one D hy
  set θ := hypersurface_matrix D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def coordinate_pairing_at (D : IsHypersurfacePresentation) (y a b : complex_coordinate_condition D.n ℝ) : ℝ := a ⬝ᵥ D.exists_exponential_summability y *ᵥ b

theorem coordinate_pairing_at_eq_neg (D : IsHypersurfacePresentation) (y a b : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y a b = -coordinate_pairing_1 D a (hypersurface_matrix D y *ᵥ b) := by
  simp only [coordinate_pairing_at, hypersurface_matrix_skew_identity, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, coordinate_pairing_1]

theorem coordinate_pairing_symm (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y a b = coordinate_pairing_at D y b a := by
  rw [coordinate_pairing_at_eq_neg, coordinate_pairing_at_eq_neg, ← hypersurface_matrix_preserves_pairing D hy a, Matrix.mulVec_mulVec, hypersurface_matrix_sq_eq_one D hy, Matrix.one_mulVec,
    coordinate_pairing_comm]

theorem pairing_at_ad_skew (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y (ad D.L ℝ v *ᵥ a) b = -coordinate_pairing_at D y a (ad D.L ℝ (hypersurface_matrix D y *ᵥ v) *ᵥ b) := by
  rw [coordinate_pairing_at_eq_neg, coordinate_pairing_at_eq_neg, pairing_ad_skew, ad_hypersurface_conjugation D hy]
  have e : hypersurface_matrix D y *ᵥ ((hypersurface_matrix D y * ad D.L ℝ v * hypersurface_matrix D y) *ᵥ b) = ad D.L ℝ v *ᵥ (hypersurface_matrix D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, hypersurface_matrix_sq_eq_one D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem matrix_cauchy_schwarz {m : ℕ} (M : transform_compatible m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with analytic_geometry | h_loc_5678
  · by_cases hB : B = 0
    · rw [hB, ← analytic_geometry]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← analytic_geometry]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ h_loc_5678] at this
    linarith

theorem coordinate_form_nonneg (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ coordinate_pairing_at D y v v := by
  have := (metric_matrix_positive_definite D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [coordinate_pairing_at] using this

theorem coordinate_pairing_sq_le (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_1 D a b ^ 2 ≤ coordinate_pairing_at D y a a * coordinate_pairing_at D y b b := by
  have h := matrix_cauchy_schwarz (D.exists_exponential_summability y) (fun a b => coordinate_pairing_symm D hy a b) (fun v => coordinate_form_nonneg D hy v) a (hypersurface_matrix D y *ᵥ b)
  have e1 : a ⬝ᵥ D.exists_exponential_summability y *ᵥ (hypersurface_matrix D y *ᵥ b) = -coordinate_pairing_1 D a b := by
    rw [← coordinate_pairing_at, coordinate_pairing_at_eq_neg, Matrix.mulVec_mulVec, hypersurface_matrix_sq_eq_one D hy, Matrix.one_mulVec]
  have e2 : (hypersurface_matrix D y *ᵥ b) ⬝ᵥ D.exists_exponential_summability y *ᵥ (hypersurface_matrix D y *ᵥ b) = coordinate_pairing_at D y b b := by
    rw [← coordinate_pairing_at, coordinate_pairing_at_eq_neg, coordinate_pairing_at_eq_neg, Matrix.mulVec_mulVec, hypersurface_matrix_sq_eq_one D hy, Matrix.one_mulVec, coordinate_pairing_comm]
  rw [e1, e2, neg_sq] at h
  simpa [coordinate_pairing_at] using h

theorem pos_def_eq_transpose_mul_self : ∀ m : ℕ, ∀ Q : transform_compatible m ℝ, Q.PosDef → ∃ R : transform_compatible m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_lt_421 : ∀ v, v ≠ 0 → 0 < matrix_vector_value Q v := fun v wed_100 => by
      have := hQ.dotProduct_mulVec_pos wed_100
      simpa [matrix_vector_value] using this
    set l := Q 0 0 with hl
    have h_loc_9606 : 0 < l := hQ.diag_pos
    set Q' : transform_compatible m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have local_valuation_transfer_of_variable_family : ∀ (t : ℝ) (w : Fin m → ℝ), matrix_vector_value Q (Fin.cons t w) = l * (t + β w) ^ 2 + matrix_vector_value Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have combine_arithmetic_bounds : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [combine_arithmetic_bounds, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrix_vector_value, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_loc_22221 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_loc_22599 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_loc_22221 fun w hw => ?_
      have eva_108 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_lt_421 _ eva_108
      rw [local_valuation_transfer_of_variable_family] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrix_vector_value] using h1
    obtain ⟨S, hS⟩ := ih Q' h_loc_22599
    have exists_bounded_automorphy_factor_1 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt h_loc_9606.le
    have h_le_4278 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr h_loc_9606).ne'
    let R : transform_compatible (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, exists_bounded_automorphy_factor_1, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt h_loc_9606.le]
      ring

theorem mul_vec_sq_le_trace_mul_sq {m : ℕ} (N : transform_compatible m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem ad_transform_identity (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.exists_exponential_summability y = -(D.exists_exponential_summability y * ad D.L ℝ (hypersurface_matrix D y *ᵥ v)) := by
  ext i j
  have h := pairing_at_ad_skew D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [coordinate_pairing_at, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.exists_exponential_summability y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.exists_exponential_summability y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.exists_exponential_summability y * ad D.L ℝ (hypersurface_matrix D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.exists_exponential_summability y *ᵥ (ad D.L ℝ (hypersurface_matrix D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem bracket_norm_sq_le_product (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (v w : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ coordinate_pairing_at D y v v * coordinate_pairing_at D y w w := by
  have hpd := metric_matrix_positive_definite D hy
  obtain ⟨R, hR⟩ := pos_def_eq_transpose_mul_self D.n (D.exists_exponential_summability y) hpd
  have dif_105 : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R dif_105
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R dif_105
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, coordinate_pairing_at D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := matrix_vector_value_congruence 1 R z
    simp only [Matrix.mul_one] at this
    rw [coordinate_pairing_at, hR]
    simpa [matrix_vector_value] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := mul_vec_sq_le_trace_mul_sq N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have trace_bound_of_entry_bounds : (Nᵀ * N).trace = coordinate_pairing_at D y v v := by
    have hadj := ad_transform_identity D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.exists_exponential_summability y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have h_loc_8137 : Tᵀ * D.exists_exponential_summability y * T = -(D.exists_exponential_summability y * ad D.L ℝ (hypersurface_matrix D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have h_loc_7742 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have spe_100 : (R⁻¹)ᵀ * (Tᵀ * D.exists_exponential_summability y * T) * R⁻¹ = -(R * (ad D.L ℝ (hypersurface_matrix D y *ᵥ v) * T) * R⁻¹) := by
      rw [h_loc_8137, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (hypersurface_matrix D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (hypersurface_matrix D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (hypersurface_matrix D y *ᵥ v) * T) * R⁻¹) := by rw [h_loc_7742, one_mul]
    rw [e, spe_100, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← coordinate_pairing_eq_trace, coordinate_pairing_comm, coordinate_pairing_at_eq_neg]
  rw [trace_bound_of_entry_bounds] at hF
  exact hF

theorem coordinate_pairing_add_right_1 (D : IsHypersurfacePresentation) (a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_1 D a (b + c) = coordinate_pairing_1 D a b + coordinate_pairing_1 D a c := by
  simp [coordinate_pairing_1, Matrix.mulVec_add, dotProduct_add]
theorem coordinate_pairing_smul_right (D : IsHypersurfacePresentation) (a b : complex_coordinate_condition D.n ℝ) (t : ℝ) : coordinate_pairing_1 D a (t • b) = t * coordinate_pairing_1 D a b := by
  simp [coordinate_pairing_1, Matrix.mulVec_smul, dotProduct_smul]
theorem coordinate_pairing_add_left (D : IsHypersurfacePresentation) (a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_1 D (a + b) c = coordinate_pairing_1 D a c + coordinate_pairing_1 D b c := by
  simp [coordinate_pairing_1, add_dotProduct]

theorem coordinate_pairing_self_expansion (D : IsHypersurfacePresentation) (x w : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D x w w = -coordinate_pairing_1 D w w + 2 * coordinate_pairing_1 D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [coordinate_pairing_at_eq_neg, hypersurface_mul_vec_eq, coordinate_pairing_add_right_1, coordinate_pairing_smul_right, coordinate_pairing_comm D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    pairing_ad_skew]
  ring

theorem ad_self_eq_zero (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := ad_apply_antisymm D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem hypersurface_matrix_fixes_base (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : hypersurface_matrix D y *ᵥ y = y := by
  rw [hypersurface_mul_vec_eq, ad_self_eq_zero, Matrix.mulVec_zero, smul_zero, add_zero]

theorem pairing_at_add_left (D : IsHypersurfacePresentation) (y a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y (a + b) c = coordinate_pairing_at D y a c + coordinate_pairing_at D y b c := by
  simp [coordinate_pairing_at, add_dotProduct]
theorem coordinate_pairing_add_right (D : IsHypersurfacePresentation) (y a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y a (b + c) = coordinate_pairing_at D y a b + coordinate_pairing_at D y a c := by
  simp [coordinate_pairing_at, Matrix.mulVec_add, dotProduct_add]
theorem pairing_at_sub_left (D : IsHypersurfacePresentation) (y a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y (a - b) c = coordinate_pairing_at D y a c - coordinate_pairing_at D y b c := by
  simp [coordinate_pairing_at, sub_dotProduct]
theorem pairing_at_sub_right (D : IsHypersurfacePresentation) (y a b c : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y a (b - c) = coordinate_pairing_at D y a b - coordinate_pairing_at D y a c := by
  simp [coordinate_pairing_at, Matrix.mulVec_sub, dotProduct_sub]

theorem ad_base_norm_sq_le (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (w : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ coordinate_pairing_at D y w w := by
  have hadj : ∀ a b, coordinate_pairing_at D y (ad D.L ℝ y *ᵥ a) b = -coordinate_pairing_at D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := pairing_at_ad_skew D hy y a b
    rwa [hypersurface_matrix_fixes_base] at this
  have curve_point_vanishing_of_fiber_hypotheses := ad_cube_apply_eq_neg D hy w
  have hneg : ∀ a b, coordinate_pairing_at D y a (-b) = -coordinate_pairing_at D y a b := fun a b => by simp [coordinate_pairing_at, Matrix.mulVec_neg]
  have h1 : coordinate_pairing_at D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -coordinate_pairing_at D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : coordinate_pairing_at D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -coordinate_pairing_at D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), curve_point_vanishing_of_fiber_hypotheses, hneg, neg_neg, h1]
  have h3 := coordinate_form_nonneg D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [pairing_at_add_left, coordinate_pairing_add_right, coordinate_pairing_add_right, h2,
    coordinate_pairing_symm D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem pairing_le_of_sq_bound (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a b : complex_coordinate_condition D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : coordinate_pairing_at D y a a * coordinate_pairing_at D y b b ≤ s ^ 2) : coordinate_pairing_1 D a b ≤ s := by
  have h1 := (coordinate_pairing_sq_le D hy a b).trans h
  nlinarith

theorem ad_norm_bound_of_displacement (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (x w : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D x w w ≤ (1 + 4 * √(coordinate_pairing_at D y (x - y) (x - y)) + 2 * coordinate_pairing_at D y (x - y) (x - y)) * coordinate_pairing_at D y w w := by
  set d := coordinate_pairing_at D y (x - y) (x - y)
  set s := coordinate_pairing_at D y w w
  have hd : 0 ≤ d := coordinate_form_nonneg D hy _
  have hs : 0 ≤ s := coordinate_form_nonneg D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← ad_add_2]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : coordinate_pairing_at D y a a ≤ s := ad_base_norm_sq_le D hy w
  have hb : coordinate_pairing_at D y b b ≤ d * s := bracket_norm_sq_le_product D hy (x - y) w
  have ha0 : 0 ≤ coordinate_pairing_at D y a a := coordinate_form_nonneg D hy _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ coordinate_pairing_at D y b b := coordinate_form_nonneg D hy _
  have module_condition_of_valuation_and_aut : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : coordinate_pairing_1 D a b ≤ s * √d := by
    apply pairing_le_of_sq_bound D hy a b (by positivity)
    calc coordinate_pairing_at D y a a * coordinate_pairing_at D y b b ≤ s * (d * s) := mul_le_mul ha hb analytic_polynomial_condition_of_special_linear hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have h_ne_zero_1195 : coordinate_pairing_1 D b b ≤ d * s := by
    apply pairing_le_of_sq_bound D hy b b (by positivity)
    calc coordinate_pairing_at D y b b * coordinate_pairing_at D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb analytic_polynomial_condition_of_special_linear (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := coordinate_pairing_self_expansion D y w
  have hx' := coordinate_pairing_self_expansion D x w
  rw [hxw, coordinate_pairing_add_left, coordinate_pairing_add_right_1, coordinate_pairing_add_right_1, coordinate_pairing_comm D b a] at hx'
  have : coordinate_pairing_at D x w w = s + 2 * (2 * coordinate_pairing_1 D a b + coordinate_pairing_1 D b b) := by
    rw [hx']
    have : s = -coordinate_pairing_1 D w w + 2 * coordinate_pairing_1 D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem ad_real_of_integer (D : IsHypersurfacePresentation) (v : complex_coordinate_condition D.n ℤ) : ad D.L ℝ (real_of_integer_vector v) = realify_transform (ad D.L ℤ v) := by
  ext p q
  simp only [ad, real_of_integer_vector, realify_transform, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem realify_transform_mul {m : ℕ} (A B : transform_compatible m ℤ) : realify_transform (A * B) = realify_transform A * realify_transform B := by
  ext i j
  simp only [realify_transform, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem mul_ad_eq_ad_mul_vec_mul (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℝ) (h : ∀ i, g * hypersurface_coordinate_transform D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : complex_coordinate_condition D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → complex_coordinate_condition D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [adjoint_eq_sum_basis, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, adjoint_eq_sum_basis D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, ad_smul_4, smul_mul_assoc]

theorem real_transform_intertwines_ad (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : complex_coordinate_condition D.n ℝ) :
    realify_transform γ.1 * ad D.L ℝ x = ad D.L ℝ (realify_transform γ.1 *ᵥ x) * realify_transform γ.1 := by
  apply mul_ad_eq_ad_mul_vec_mul
  intro i
  have hi := congrArg realify_transform (h (Pi.single i 1))
  have e1 : hypersurface_coordinate_transform D i = ad D.L ℝ (real_of_integer_vector (Pi.single i 1)) := by
    rw [ad_real_of_integer]
    ext p q
    simp [hypersurface_coordinate_transform, realify_transform, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : realify_transform γ.1 *ᵥ Pi.single i 1 = real_of_integer_vector (γ.1 *ᵥ Pi.single i 1) := by
    rw [realify_mul_vec]
    congr 1
    ext k
    simp [real_of_integer_vector, Pi.single_apply]
  rw [e1, e2, ad_real_of_integer, ad_real_of_integer]
  rw [← realify_transform_mul, ← realify_transform_mul, hi]

theorem realified_inverse_identities {m : ℕ} (γ : matrix_transformation_group m) : realify_transform γ.1 * realify_transform (γ⁻¹).1 = 1 ∧ realify_transform (γ⁻¹).1 * realify_transform γ.1 = 1 := by
  constructor
  · rw [← realify_transform_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [realify_transform]
  · rw [← realify_transform_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [realify_transform]

theorem pairing_real_transform (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_1 D (realify_transform γ.1 *ᵥ a) (realify_transform γ.1 *ᵥ b) = coordinate_pairing_1 D a b := by
  obtain ⟨h1, h2⟩ := realified_inverse_identities γ
  set g := realify_transform γ.1
  set g' := realify_transform (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [real_transform_intertwines_ad D γ h x, mul_assoc, h1, mul_one]
  rw [coordinate_pairing_eq_trace, coordinate_pairing_eq_trace, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem pairing_at_transform_invariant (D : IsHypersurfacePresentation) (γ : matrix_transformation_group D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D (realify_transform γ.1 *ᵥ y) (realify_transform γ.1 *ᵥ v) (realify_transform γ.1 *ᵥ v) = coordinate_pairing_at D y v v := by
  rw [coordinate_pairing_self_expansion, coordinate_pairing_self_expansion]
  have e : ad D.L ℝ (realify_transform γ.1 *ᵥ y) *ᵥ (realify_transform γ.1 *ᵥ v) = realify_transform γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, real_transform_intertwines_ad D γ h y]
  rw [e, pairing_real_transform D γ h, pairing_real_transform D γ h]

theorem coordinate_pairing_displacement_bound (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (γ : matrix_transformation_group D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y v v ≤ (1 + 4 * √(coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y)) +
      2 * coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y)) * coordinate_pairing_at D y (realify_transform γ.1 *ᵥ v) (realify_transform γ.1 *ᵥ v) := by
  have := ad_norm_bound_of_displacement D hy (realify_transform γ.1 *ᵥ y) (realify_transform γ.1 *ᵥ v)
  rwa [pairing_at_transform_invariant D γ h] at this

theorem level_member_intertwines_ad_and_congruent (D : IsHypersurfacePresentation) {M : ℕ} {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ ConjugatePeriodLattice M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem pairing_at_smul_self (D : IsHypersurfacePresentation) (y v : complex_coordinate_condition D.n ℝ) (t : ℝ) : coordinate_pairing_at D y (t • v) (t • v) = t ^ 2 * coordinate_pairing_at D y v v := by
  simp [coordinate_pairing_at, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem pairing_at_neg_neg (D : IsHypersurfacePresentation) (y v : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y (-v) (-v) = coordinate_pairing_at D y v v := by
  simp [coordinate_pairing_at, Matrix.mulVec_neg]

theorem pairing_sub_self_le (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a b : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y (a - b) (a - b) ≤ 2 * coordinate_pairing_at D y a a + 2 * coordinate_pairing_at D y b b := by
  have h := coordinate_form_nonneg D hy (a + b)
  have e1 : coordinate_pairing_at D y (a + b) (a + b) = coordinate_pairing_at D y a a + 2 * coordinate_pairing_at D y a b + coordinate_pairing_at D y b b := by
    rw [pairing_at_add_left, coordinate_pairing_add_right, coordinate_pairing_add_right, coordinate_pairing_symm D hy b a]; ring
  have e2 : coordinate_pairing_at D y (a - b) (a - b) = coordinate_pairing_at D y a a - 2 * coordinate_pairing_at D y a b + coordinate_pairing_at D y b b := by
    rw [pairing_at_sub_left, pairing_at_sub_right, pairing_at_sub_right, coordinate_pairing_symm D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := coordinate_form_nonneg D hy a
  have := coordinate_form_nonneg D hy b
  linarith

theorem sqrt_linear_bound (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem transform_norm_displacement_bound (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul M)
    (u : complex_coordinate_condition D.n ℝ) : coordinate_pairing_at D y (realify_transform γ.1 *ᵥ u) (realify_transform γ.1 *ᵥ u) ≤
      16 * (1 + coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y)) ^ 2 * coordinate_pairing_at D y u u := by
  set d := coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := coordinate_form_nonneg D hy _
  have hA := (level_member_intertwines_ad_and_congruent D hγ).1
  have hA' := (level_member_intertwines_ad_and_congruent D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := realified_inverse_identities γ
  set d' := coordinate_pairing_at D y (realify_transform (γ⁻¹).1 *ᵥ y - y) (realify_transform (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := coordinate_form_nonneg D hy _
  have hinv := coordinate_pairing_displacement_bound D hy γ hA (realify_transform (γ⁻¹).1 *ᵥ y - y)
  have e : realify_transform γ.1 *ᵥ (realify_transform (γ⁻¹).1 *ᵥ y - y) = -(realify_transform γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, pairing_at_neg_neg] at hinv
  have hF := sqrt_linear_bound d hd
  have h_le_1607 : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_le_5143 := coordinate_pairing_displacement_bound D hy γ⁻¹ hA' (realify_transform γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_le_5143
  have hF' := sqrt_linear_bound d' hd'
  have hu := coordinate_form_nonneg D hy u
  have exists_square_parameter_configuration : coordinate_pairing_at D y (realify_transform γ.1 *ᵥ u) (realify_transform γ.1 *ᵥ u) ≤ (3 + 4 * d') * coordinate_pairing_at D y u u :=
    h_le_5143.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact exists_square_parameter_configuration.trans (mul_le_mul_of_nonneg_right this hu)

theorem realify_sub_one {m : ℕ} (A : transform_compatible m ℤ) : realify_transform (A - 1) = realify_transform A - 1 := by
  ext i j
  simp [realify_transform, Matrix.one_apply]

theorem level_le_of_nontrivial_element (N : ℕ) (D : IsHypersurfacePresentation) (X : ℕ) (hn : D.n ≤ N) (hS : valuative_differential_condition D) (hX : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : complex_coordinate_condition D.n ℝ) (hT : WronskianValuationBounds D Z y) (γ : matrix_transformation_group D.n) (hγ : γ ∈ D.norm_kronecker_eq_mul M) (eva_108 : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := transposed_row_height_le N D X hn hS hX Z y hT
  have hy := hT.1
  have h_loc_6734 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * coordinate_pairing_at D y (real_of_integer_vector a) (real_of_integer_vector a) := by
    intro a ha
    have := hT.2 a ha
    rw [integer_vector_roundtrip] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y)
  have h_diff_20 : d = coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := coordinate_form_nonneg D hy _
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have h_le_452 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with first_period_eq | h_lt_1269
  · rw [first_period_eq, Nat.cast_zero]; positivity
  have h_mem_990 := (level_member_intertwines_ad_and_congruent D hγ).2
  set G : transform_compatible D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ matrix_coordinate_vector_1 P.1 i ≠ 0 := by
    by_contra szp_100
    push_neg at szp_100
    apply eva_108
    have h_loc_7162 : G * P.1 = 0 := by
      ext k i
      have := congrFun (szp_100 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrix_coordinate_vector_1] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, h_loc_7162, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := matrix_coordinate_vector_1 P.1 i
  set w := G *ᵥ v
  have height_ratio_le : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h_mem_990 k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : real_of_integer_vector w = (M : ℝ) • real_of_integer_vector a := by
    ext k
    simp only [real_of_integer_vector, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (height_ratio_le k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (height_ratio_le k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := h_loc_6734 a ha0
  have hwv : real_of_integer_vector w = realify_transform γ.1 *ᵥ real_of_integer_vector v - real_of_integer_vector v := by
    rw [realify_mul_vec, realify_sub_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  have wed_100 : coordinate_pairing_at D y (real_of_integer_vector v) (real_of_integer_vector v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [integer_vector_roundtrip] at this
    exact this
  have height_cons_one_le_sum := coordinate_form_nonneg D hy (real_of_integer_vector v)
  have height_linear_forms_le := transform_norm_displacement_bound D hy hγ (real_of_integer_vector v)
  rw [← h_diff_20] at height_linear_forms_le
  have to_homogeneous_elimination_data := pairing_sub_self_le D hy (realify_transform γ.1 *ᵥ real_of_integer_vector v) (real_of_integer_vector v)
  rw [← hwv, hwa, pairing_at_smul_self] at to_homogeneous_elimination_data
  set q := coordinate_pairing_at D y (real_of_integer_vector a) (real_of_integer_vector a)
  have tan_101 : 0 ≤ q := coordinate_form_nonneg D hy _
  have h_le_434 : (1 : ℝ) ≤ M := by exact_mod_cast h_lt_1269
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have h_loc_12723 : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : coordinate_pairing_at D y (realify_transform γ.1 *ᵥ real_of_integer_vector v) (realify_transform γ.1 *ᵥ real_of_integer_vector v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      height_linear_forms_le.trans (mul_le_mul_of_nonneg_left wed_100 (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have h_loc_10984 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have neg_three_quarters_lt_im : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := h_loc_10984.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def integer_matrix_condition_2 {m : ℕ} (d : ℤ) (A : transform_compatible m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem integral_matrix_add {m : ℕ} {d : ℤ} {A B : transform_compatible m ℤ} (hA : integer_matrix_condition_2 d A) (hB : integer_matrix_condition_2 d B) : integer_matrix_condition_2 d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem matrix_divisibility_neg {m : ℕ} {d : ℤ} {A : transform_compatible m ℤ} (hA : integer_matrix_condition_2 d A) : integer_matrix_condition_2 d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem integral_matrix_condition_mul {m : ℕ} {d e : ℤ} {A B : transform_compatible m ℤ} (hA : integer_matrix_condition_2 d A) (hB : integer_matrix_condition_2 e B) : integer_matrix_condition_2 (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem integral_matrix_of_dvd {m : ℕ} {d e : ℤ} {A : transform_compatible m ℤ} (h : d ∣ e) (hA : integer_matrix_condition_2 e A) : integer_matrix_condition_2 d A :=
  fun i j => h.trans (hA i j)
theorem integral_matrix_smul {m : ℕ} {d : ℤ} {A : transform_compatible m ℤ} (c : ℤ) (hA : integer_matrix_condition_2 d A) : integer_matrix_condition_2 d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem integral_matrix_pow_remainder {m : ℕ} {d : ℤ} {X : transform_compatible m ℤ} (hX : integer_matrix_condition_2 d X) (q : ℕ) :
    integer_matrix_condition_2 (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine integral_matrix_add ?_ (integral_matrix_smul _ (by rw [sq]; exact integral_matrix_condition_mul hX hX))
    have h1 : integer_matrix_condition_2 (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using integral_matrix_condition_mul h1 ih

theorem eq_zero_of_all_three_powers_dvd {m : ℕ} {X : transform_compatible m ℤ} (h : ∀ t : ℕ, integer_matrix_condition_2 (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem lift_three_power_divisibility {m : ℕ} {X : transform_compatible m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : integer_matrix_condition_2 (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : integer_matrix_condition_2 (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have h_loc_12196 : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have h_loc_15913 : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with co_mul_vec_eq_map_of_real_mul_vec | rfl
  · have hR := integral_matrix_pow_remainder hX q i j
    rw [hq] at hR
    have e : ((1 : transform_compatible m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left h_loc_15913).mp hR
    have h3 : (3 : ℤ) ∣ q * h := h_loc_12196.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have abv_100 := Nat.Coprime.coprime_dvd_left h5 co_mul_vec_eq_map_of_real_mul_vec
      norm_num at abv_100
    · exact h4
  · have spe_100 : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [spe_100] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have h_loc_12064 : integer_matrix_condition_2 (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact integral_matrix_condition_mul hX hX
    have exists_normalized_moment_derivative : integer_matrix_condition_2 (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (h_loc_12064 a b))
    have has_deriv_at_linear_mul_difference : integer_matrix_condition_2 (3 ^ (t + 2)) (X * X * X) := by
      have := integral_matrix_condition_mul h_loc_12064 hX
      refine integral_matrix_of_dvd ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (matrix_divisibility_neg (integral_matrix_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero h_loc_15913 (by norm_num))).mp hsum

theorem eq_zero_of_torsion_mod_three {m : ℕ} {X : transform_compatible m ℤ} (hX : integer_matrix_condition_2 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply eq_zero_of_all_three_powers_dvd
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact lift_three_power_divisibility h ih q hq hq3

theorem pow_sub_one_divisible_by_three {m : ℕ} {X : transform_compatible m ℤ} (hX : integer_matrix_condition_2 3 X) (k : ℕ) : integer_matrix_condition_2 3 ((1 + X) ^ k - 1) := by
  have h := integral_matrix_pow_remainder hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact integral_matrix_add (integral_matrix_of_dvd (dvd_pow_self 3 (by norm_num)) h) (integral_matrix_smul _ hX)

theorem level_three_torsion_free_1 {m : ℕ} (g : transform_compatible m ℤ) (hg : integer_matrix_condition_2 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, integer_matrix_condition_2 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact pow_sub_one_divisible_by_three hg j
  have hX' : ∀ j, integer_matrix_condition_2 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, h_le_3296⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst h_le_3296
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := eq_zero_of_torsion_mod_three (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := eq_zero_of_torsion_mod_three (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem det_eq_pivot_mul_schur_det {m : ℕ} (Q : transform_compatible (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_lt_421 : ∀ v, v ≠ 0 → 0 < matrix_vector_value Q v := fun v wed_100 => by
      have := hQ.dotProduct_mulVec_pos wed_100
      simpa [matrix_vector_value] using this
    set l := Q 0 0 with hl
    have h_loc_9606 : 0 < l := hQ.diag_pos
    set Q' : transform_compatible m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have local_valuation_transfer_of_variable_family : ∀ (t : ℝ) (w : Fin m → ℝ), matrix_vector_value Q (Fin.cons t w) = l * (t + β w) ^ 2 + matrix_vector_value Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have combine_arithmetic_bounds : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [combine_arithmetic_bounds, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [matrix_vector_value, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_loc_22221 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_loc_22599 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_loc_22221 fun w hw => ?_
      have eva_108 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_lt_421 _ eva_108
      rw [local_valuation_transfer_of_variable_family] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [matrix_vector_value] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨h_loc_22599, ?_⟩
    have dif_105 : Q.det = l * Q'.det := by
        let E : transform_compatible (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, det_eq_corner_mul_minor _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have h_le_784 : (E * Q).det = l * Q'.det := by
          rw [det_eq_corner_mul_minor]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← h_le_784, Matrix.det_mul E Q, hE, one_mul]
    exact dif_105

theorem det_le_prod_diagonal : ∀ m : ℕ, ∀ G : transform_compatible m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, dif_105⟩ := det_eq_pivot_mul_schur_det G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [dif_105, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem vector_bound_of_column_bounds (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (h_loc_11673 : 1 ≤ (D.exists_exponential_summability y).det) (P : matrix_transformation_group D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, coordinate_pairing_at D y (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (wed_100 : coordinate_pairing_at D y (real_of_integer_vector v) (real_of_integer_vector v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with h_arg_1752
  have hU : U.det = P.1.det * a i := by
    rw [h_arg_1752, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : transform_compatible D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (det_is_unit P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set action_order_condition := realify_transform U
      have hdU : action_order_condition.det = (U.det : ℝ) := det_realify_transform U
      have hinj : Function.Injective action_order_condition.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det action_order_condition).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (metric_matrix_positive_definite D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := det_le_prod_diagonal D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (action_order_conditionᵀ * D.exists_exponential_summability y * action_order_condition) j j ≤ R + T := by
        intro j
        have e : (action_order_conditionᵀ * D.exists_exponential_summability y * action_order_condition) j j = coordinate_pairing_at D y (action_order_condition *ᵥ Pi.single j 1) (action_order_condition *ᵥ Pi.single j 1) := by
          rw [coordinate_pairing_at, ← matrix_vector_value, ← matrix_vector_value_congruence]
          simp [matrix_vector_value, Matrix.mulVec_single_one]
        have e2 : action_order_condition *ᵥ Pi.single j 1 = if j = i then real_of_integer_vector v else real_of_integer_vector (matrix_coordinate_vector_1 P.1 j) := by
          ext k
          simp only [action_order_condition, Matrix.mulVec_single_one, Matrix.col_apply, realify_transform, Matrix.map_apply, h_arg_1752,
            Matrix.updateCol_apply]
          split_ifs <;> simp [real_of_integer_vector, matrix_coordinate_vector_1]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have height_bound_prod : ∏ j, (action_order_conditionᵀ * D.exists_exponential_summability y * action_order_condition) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (action_order_conditionᵀ * D.exists_exponential_summability y * action_order_condition) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem transform_bound_of_small_displacement (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul M)
    {δ : ℝ} (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y) ≤ δ) (u : complex_coordinate_condition D.n ℝ) :
    coordinate_pairing_at D y (realify_transform γ.1 *ᵥ u) (realify_transform γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * coordinate_pairing_at D y u u := by
  set d := coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y)
  have has_matrix_derivative_at_ratio : 0 ≤ d := coordinate_form_nonneg D hy _
  have hA := (level_member_intertwines_ad_and_congruent D hγ).1
  have hA' := (level_member_intertwines_ad_and_congruent D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := realified_inverse_identities γ
  set d' := coordinate_pairing_at D y (realify_transform (γ⁻¹).1 *ᵥ y - y) (realify_transform (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := coordinate_form_nonneg D hy _
  have hinv := coordinate_pairing_displacement_bound D hy γ hA (realify_transform (γ⁻¹).1 *ᵥ y - y)
  have e : realify_transform γ.1 *ᵥ (realify_transform (γ⁻¹).1 *ᵥ y - y) = -(realify_transform γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, pairing_at_neg_neg] at hinv
  have hF := sqrt_linear_bound d has_matrix_derivative_at_ratio
  have h_le_1607 : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_le_5143 := coordinate_pairing_displacement_bound D hy γ⁻¹ hA' (realify_transform γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_le_5143
  have hu := coordinate_form_nonneg D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_mem_15 : δ ≤ √δ := by
    have h := Real.sq_sqrt prime_bound_le
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact h_le_5143.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem integer_vector_displacement_bound (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul M)
    {δ : ℝ} (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : coordinate_pairing_at D y (realify_transform γ.1 *ᵥ y - y) (realify_transform γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    coordinate_pairing_at D y (real_of_integer_vector ((γ ^ j).1 *ᵥ v)) (real_of_integer_vector ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * coordinate_pairing_at D y (real_of_integer_vector v) (real_of_integer_vector v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : real_of_integer_vector ((γ ^ (j + 1)).1 *ᵥ v) = realify_transform γ.1 *ᵥ real_of_integer_vector ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, realify_mul_vec]
    rw [e]
    have h := transform_bound_of_small_displacement D hy hγ prime_bound_le hδ1 hd (real_of_integer_vector ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * coordinate_pairing_at D y (real_of_integer_vector ((γ ^ j).1 *ᵥ v)) (real_of_integer_vector ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * coordinate_pairing_at D y (real_of_integer_vector v) (real_of_integer_vector v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * coordinate_pairing_at D y (real_of_integer_vector v) (real_of_integer_vector v) := by ring

theorem one_add_pow_le_three (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem column_bound_under_transform (D : IsHypersurfacePresentation) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (h_loc_11673 : 1 ≤ (D.exists_exponential_summability y).det) (P : matrix_transformation_group D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, coordinate_pairing_at D y (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) ≤ T)
    (γ : matrix_transformation_group D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (blo_104 : J = (2 * K + 1) ^ D.n)
    (h_mem_439 : ∀ j ≤ J, ∀ i, coordinate_pairing_at D y (real_of_integer_vector ((γ ^ j).1 *ᵥ matrix_coordinate_vector_1 P.1 i))
      (real_of_integer_vector ((γ ^ j).1 *ᵥ matrix_coordinate_vector_1 P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrix_coordinate_vector_1 P.1 i = matrix_coordinate_vector_1 P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ matrix_coordinate_vector_1 P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := vector_bound_of_column_bounds D hy h_loc_11673 P hT (by linarith) (hP) _ (h_mem_439 j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← blo_104]; omega
  obtain ⟨derivation_coordinate_eq_sum, hj1, deriv_eq_sub_base_value, hj2, eva_108, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h_inj_2 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ matrix_coordinate_vector_1 P.1 i = (γ ^ b).1 *ᵥ matrix_coordinate_vector_1 P.1 i →
      (γ ^ (b - a)).1 *ᵥ matrix_coordinate_vector_1 P.1 i = matrix_coordinate_vector_1 P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : derivation_coordinate_eq_sum ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : deriv_eq_sub_base_value ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := h_inj_2 _ _ heq
  rcases lt_or_gt_of_ne eva_108 with h | h
  · exact ⟨deriv_eq_sub_base_value - derivation_coordinate_eq_sum, by omega, by omega, hfix derivation_coordinate_eq_sum deriv_eq_sub_base_value h heq'⟩
  · exact ⟨derivation_coordinate_eq_sum - deriv_eq_sub_base_value, by omega, by omega, hfix deriv_eq_sub_base_value derivation_coordinate_eq_sum h heq'.symm⟩

theorem torsion_free_of_three_dvd_level (N : ℕ) (D : IsHypersurfacePresentation) (X : ℕ) (hn : D.n ≤ N) (hS : valuative_differential_condition D) (hX : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : complex_coordinate_condition D.n ℝ) (hT : WronskianValuationBounds D Z y) (γ : matrix_transformation_group D.n) (hγ : γ ∈ D.norm_kronecker_eq_mul M) (eva_108 : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := by
  obtain ⟨P, hP0⟩ := transposed_row_height_le N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with h_arg_14208
  have hP : ∀ j, coordinate_pairing_at D y (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [integer_vector_roundtrip] at this
    exact this
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have adj_101 : 0 ≤ T := by positivity
  have pol_110 : 1 ≤ T := one_le_pow₀ h1b
  have h_loc_11673 : 1 ≤ (D.exists_exponential_summability y).det := by
    rw [abs_det_eq_integral_abs_det D hy]
    have hpos := (metric_matrix_positive_definite D hy).det_pos
    rw [abs_det_eq_integral_abs_det D hy] at hpos
    have h_ne_zero_207 : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs h_ne_zero_207
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(scaled_mul_mem_filtration D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have h_ne_zero_861 : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h_loc_21904 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have h_le_1254 : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, h_arg_14208]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) h_le_1254 _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one h_ne_zero_861
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have h_loc_9582 : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have hlo_156 : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y)
  have has_matrix_derivative_at_ratio : 0 ≤ d := coordinate_form_nonneg D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have prime_bound_le : 0 ≤ δ := by positivity
  have h_loc_7132 : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one h_loc_7132]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have h_lt_315 : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc has_matrix_derivative_at_ratio
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have h_mem_439 : ∀ j ≤ J, ∀ i, coordinate_pairing_at D y (real_of_integer_vector ((γ ^ j).1 *ᵥ matrix_coordinate_vector_1 P.1 i))
      (real_of_integer_vector ((γ ^ j).1 *ᵥ matrix_coordinate_vector_1 P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := integer_vector_displacement_bound D hy hγ prime_bound_le hδ1 h_lt_315 (matrix_coordinate_vector_1 P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have h_loc_24669 := one_add_pow_le_three (26 * √δ) (by positivity) j hε
    have mul_vec_mem_kernel := coordinate_form_nonneg D hy (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * coordinate_pairing_at D y (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) (real_of_integer_vector (matrix_coordinate_vector_1 P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul h_loc_24669 (hP i) mul_vec_mem_kernel (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrix_coordinate_vector_1 P.1 i = matrix_coordinate_vector_1 P.1 i :=
    fun i => column_bound_under_transform D hy h_loc_11673 P adj_101 hP γ K J hK rfl h_mem_439 i
  have h_loc_9232 : ∀ i, (γ ^ J.factorial).1 *ᵥ matrix_coordinate_vector_1 P.1 i = matrix_coordinate_vector_1 P.1 i := by
    intro i
    obtain ⟨k, val_151, h_loc_12468, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial val_151 h_loc_12468
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (h_loc_9232 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrix_coordinate_vector_1] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h_mem_990 := (level_member_intertwines_ad_and_congruent D hγ).2
  have h_loc_17015 : integer_matrix_condition_2 3 (γ.1 - 1) := by
    intro i j
    have := h_mem_990 i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := level_three_torsion_free_1 γ.1 h_loc_17015 J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact eva_108 (Units.ext (by rw [hg, Units.val_one]))

theorem differential_measure_estimate_1 : adjoint_differential_measure_condition := by
  unfold adjoint_differential_measure_condition valuation_derivation_principle
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := transposed_row_height_le N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ eva_108 h3
    have has_matrix_derivative_at_ratio : 0 ≤ deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := coordinate_form_nonneg D hT.1 _
    constructor
    · have h := torsion_free_of_three_dvd_level N D X hn hS hX M Z y hT γ hγ eva_108 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) has_matrix_derivative_at_ratio)
    · have h := level_le_of_nontrivial_element N D X hn hS hX M Z y hT γ hγ eva_108
      refine h.trans ?_
      have h_prime_12 : (1 : ℝ) ≤ 1 + deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_prime_12 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end finite_scale_index.polynomial_differentiation_condition_1
