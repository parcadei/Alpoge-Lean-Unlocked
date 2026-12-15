import P.PolynomialSpecializationProperty_M84950

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.explicit_polynomial_bound
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial Height
open Fintype (card)

theorem projective_point_field_condition_mono_1 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : IntegralPolynomialModel.projective_point_field_condition X b P) :
    IntegralPolynomialModel.projective_point_field_condition X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem auxiliary_index_card_le (A L : ℕ) (h : A ≤ L) : 2 * (2 ^ 2 ^ L + 2 ^ A) + 2 ≤ 2 ^ 2 ^ (L + 2) := by
  have h1 : 2 ^ A ≤ 2 ^ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.lt_two_pow_self (n := L)).le)
  have h2 : 2 ^ 2 ^ (L + 2) = (2 ^ 2 ^ L) ^ 4 := by
    rw [pow_add, pow_mul]
    norm_num
  have hu : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [h2]
  generalize 2 ^ 2 ^ L = u at h1 hu ⊢
  have h3 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  nlinarith

theorem succ_le_two_pow_four_mul_succ (A : ℕ) : A + 1 ≤ 2 ^ (4 * A + 4) :=
  calc A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self (n := A)
    _ ≤ 2 ^ (4 * A + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_mul_add_one_le_valuation_index (A L : ℕ) : 2 * A + 1 ≤ valuation_index_bound A L := by
  unfold valuation_index_bound NumberFieldPolynomials_7.dedekind_domain_field_condition_2.polynomial_degree_bound_3
  have hK := succ_le_two_pow_four_mul_succ A
  generalize 2 ^ (4 * A + 4) = K at hK ⊢
  have h3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc 2 * A + 1 ≤ 10 ^ 12 * (K + 1) := by omega
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 10 ^ 12 * (K + 1) ^ 3 * 1 * 1 := by ring
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 * 1 * (L + 2 + 1) := Nat.mul_le_mul_left _ (by omega)

theorem twice_sq_le_valuation_power (A L m : ℕ) : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ valuation_index_bound A L := by
  have h1 := two_mul_add_one_le_valuation_index A L
  have h2 : valuation_index_bound A L ≤ 2 ^ 2 ^ valuation_index_bound A L := by
    generalize valuation_index_bound A L = n
    exact (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n)).le)
  generalize 2 ^ 2 ^ valuation_index_bound A L = N at h2
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  calc 2 * A ^ 2 ≤ 2 * (2 ^ A) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 ^ (2 * A + 1) := by ring
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    _ ≤ (m + 2) ^ N := Nat.pow_le_pow_left (by omega) N

theorem sq_le_height_parameter {A L m X : ℕ} {J : ℝ} (hX : 2 ≤ X)
    (blo_104 : ((m + 2) ^ 2 ^ 2 ^ valuation_index_bound A L : ℕ) * Real.log X ≤ J) : (A : ℝ) ^ 2 ≤ J := by
  have h1 : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ valuation_index_bound A L := twice_sq_le_valuation_power A L m
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h2 := Real.log_two_gt_d9
  generalize (m + 2) ^ 2 ^ 2 ^ valuation_index_bound A L = T at h1 blo_104
  have h_loc_21736 : 2 * (A : ℝ) ^ 2 ≤ T := by exact_mod_cast h1
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hlo_200 : (0 : ℝ) ≤ Real.log 2 := by linarith
  nlinarith [mul_le_mul h_loc_21736 hl hlo_200 hT, sq_nonneg (A : ℝ)]

theorem exceptional_generator_bound {A n : ℕ} {J : ℝ} (hA : 1 ≤ A) (blo_104 : 1 ≤ J) (hn : n ≤ A + 1) :
    (n : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) ≤
        ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J := by
  have h1 : ((A + 1 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := A)
  have h2 : ((2 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ A from (Nat.pow_le_pow_right (by norm_num) hA : 2 ^ 1 ≤ 2 ^ A))
  have hn' : (n : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hn
  push_cast at h1 h2 ⊢
  have e : (2 : ℝ) ^ (4 * A + 4) = ((2 : ℝ) ^ A) ^ 4 * 16 := by ring
  rw [e]
  generalize (2 : ℝ) ^ A = a at h1 h2 ⊢
  have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (a + 2) * (A * (a * J) + 1) ≤ 2 * a * (2 * a ^ 2 * J) := by
    have : A * (a * J) + 1 ≤ 2 * a ^ 2 * J := by
      have haJ : 0 ≤ a * J := mul_nonneg (by linarith) (by linarith)
      have t1 : (A : ℝ) * (a * J) ≤ a * (a * J) := mul_le_mul_of_nonneg_right (by linarith) haJ
      have t2 : J ≤ a * J := le_mul_of_one_le_left (by linarith) (by linarith)
      have matrix_submodule_bound_combined : a * J ≤ a * (a * J) := le_mul_of_one_le_left haJ (by linarith)
      have integral_base_of_positive_level : a * (a * J) = a ^ 2 * J := by ring
      linarith
    have : a + 2 ≤ 2 * a := by linarith
    apply mul_le_mul <;> nlinarith
  calc (n : ℝ) * ((a + 2) * (A * (a * J) + 1)) ≤ a * (2 * a * (2 * a ^ 2 * J)) := by
        apply mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    _ ≤ a ^ 4 * 16 * J := by nlinarith [sq_nonneg a, pow_pos (show (0:ℝ) < a by linarith) 4]

theorem tuple_height_of_zero_coordinate {s κ m : ℕ} {J : ℝ} (t : Fin s → ℚ) (a : Fin s) (hκ : 1 ≤ κ) (blo_104 : 0 ≤ J)
    (ha : t a = 0) :
    IntegralPolynomialModel.tuple_height_bound_1 κ m J t := by
  classical
  refine ⟨X a, X_ne_zero a, ⟨?_, fun d => ?_⟩, by simpa using ha⟩
  · rw [totalDegree_X]; exact hκ
  · rw [MvPolynomial.X, coeff_monomial]
    split_ifs <;> simp [w_arith.derivation_finset_prod, blo_104]

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.explicit_polynomial_bound

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial Height
open Fintype (card)

theorem explicit_polynomial_bound_holds : explicit_polynomial_bound := by
  intro presentation_relation local_exponent_sum_sub_correction mono height witt_transform_of_linear_independent
  intro A L m X s ι Φ _ _ e ρ y ξ J hA h_loc_18930 hs hX hρ het hξ hy blo_104
  classical
  have exh_100 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) exh_100) blo_104
  by_cases hz : ∃ a, y (e a) = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inr (explicit_polynomial_bound.tuple_height_of_zero_coordinate (y ∘ e) a Nat.one_le_two_pow h_loc_16021 ha)
  push_neg at hz
  obtain ⟨v, r, ρ', x, V, f, wed_100, hr, hsr, h_loc_17569, h_loc_2086, hx0, htan, hxe, hf, hP⟩ :=
    presentation_relation X (2 ^ 2 ^ L) (2 ^ A) s ι Φ e ρ y ξ hX hρ het hξ hz
  by_cases hF : rational_direction_bound ξ y v (2 * J)
  · exact Or.inl ⟨v, wed_100, hF⟩
  right
  have h_le_5511 : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hA1 : 1 ≤ A := by omega
  have hsq := explicit_polynomial_bound.sq_le_height_parameter (A := A) (L := L) (m := m) hX blo_104
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by exact_mod_cast hA1)) hsq
  have det_eq_weight_two_minor : (s : ℝ) ^ 2 ≤ J :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ A)) 2) hsq
  have hg := local_exponent_sum_sub_correction s {i // aeval y (ξ i) ≠ 0} (fun i => aeval y (ξ i.1))
    (Matrix.of fun a i => map_of_equiv_add_smul y (v a) (ξ i.1)) (2 * J) (fun i => i.2) hF
  have hxf : x ∘ f = fun i => aeval y (ξ i.1) := funext fun i => (hf i).1
  have h_loc_1837 : V.submatrix id f = Matrix.of fun a i => map_of_equiv_add_smul y (v a) (ξ i.1) := by
    ext a i
    simp [(hf i).2 a]
  have hg' : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.matrix_coordinate_bound (x ∘ f) (V.submatrix id f) (2 * J - (s : ℝ) ^ 2) :=
      by
    rw [hxf, h_loc_1837]
    exact hg
  have h_loc_3002 : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.matrix_coordinate_bound x V (J / ((1 : ℕ) : ℝ)) :=
    mono (Fin s) _ _ f x V _ _ (by rw [Nat.cast_one, div_one]; linarith) hg'
  have hb : ∀ l, logHeight₁ (x l) ≤ ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) := by
    intro l
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    refine (height _ ι y P _ hPb hy).trans ?_
    have h_le_7038 : (card ι : ℝ) ≤ A := by exact_mod_cast (by omega : card ι ≤ A)
    have h0 : (0 : ℝ) ≤ 2 ^ A * J := by positivity
    gcongr
  have hsum : ∑ l, logHeight₁ (x l) ≤ ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J :=
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : Fin s ⊕ Fin r,
          ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) :=
          Finset.sum_le_sum fun l _ => hb l
      _ = ((s + r : ℕ) : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) := by simp
      _ ≤ _ := explicit_polynomial_bound.exceptional_generator_bound hA1 hJ1 (by omega)
  have hrel := witt_transform_of_linear_independent (2 ^ (4 * A + 4)) 1 (L + 2) m one_pos Nat.one_le_two_pow s r X ρ' x V J hs hr
    ((hsr.trans (by omega)).trans (explicit_polynomial_bound.succ_le_two_pow_four_mul_succ A)) hX
    (fun i => ⟨explicit_polynomial_bound.projective_point_field_condition_mono_1 (by omega) (explicit_polynomial_bound.auxiliary_index_card_le A L h_loc_18930) (h_loc_17569 i).1,
        (h_loc_17569 i).2⟩)
    h_loc_2086 hx0 htan blo_104 hsum h_loc_3002
  have hxy : (fun i => x (.inl i)) = y ∘ e := funext hxe
  rw [hxy] at hrel
  exact hrel

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
