import P.SharpAbcAllDegrees_M33178

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
namespace has_algebraic_relation
open Polynomial

section analytic_family_exp_rescaling
variable {A : Type*} [CommRing A]

theorem scaled_variable_coefficient (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def small_range_specialization (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem scaled_monic_polynomial_coefficient (p : A[X]) (m c c' k : ℕ) : (small_range_specialization p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [small_range_specialization, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem nat_degree_small_range_specialization_le (p : A[X]) (m c c' : ℕ) : (small_range_specialization p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [scaled_monic_polynomial_coefficient, ite_eq_right (by omega)]

theorem small_range_specialization_monic (p : A[X]) (m c c' : ℕ) : (small_range_specialization p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (nat_degree_small_range_specialization_le p m c c') (by simp [scaled_monic_polynomial_coefficient])

theorem small_range_specialization_comp_scaled_variable (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (small_range_specialization p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [scaled_variable_coefficient, scaled_monic_polynomial_coefficient, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end analytic_family_exp_rescaling

section Order
variable {K : Type*} [Field K]

def extension_growth (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem one_le_growth_of_root {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    extension_growth g z := by
  by_contra h
  have h0 : extension_growth g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← extension_growth, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem root_multiplicity_le_nat_degree (g : K[X]) (z : K) : extension_growth g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem hasse_deriv_pred_multiplicity_eval_zero (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (extension_growth g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := one_le_growth_of_root hg hz; unfold extension_growth at this ⊢; omega)

theorem derivative_hasse_pred_eval_ne_zero [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (extension_growth g z - 1) g)).eval z ≠ 0 := by
  have h1 := one_le_growth_of_root hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (extension_growth g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (extension_growth g z - 1) = extension_growth g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section CommonModulusApproximation_1
variable {σ : Type}

theorem coefficient_height_const_mul_le (n : ℤ) (P : MvPolynomial σ ℤ) : ExplicitBounds_1.coefficient_height (MvPolynomial.C n * P) ≤
    n.natAbs * ExplicitBounds_1.coefficient_height P := by
  unfold ExplicitBounds_1.coefficient_height
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem projective_condition_const_mul {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : IntegralPolynomialModel.projective_point_field_condition X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : IntegralPolynomialModel.projective_point_field_condition X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (coefficient_height_const_mul_le n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem projective_condition_one {X B : ℕ} (hX : 1 ≤ X) : IntegralPolynomialModel.projective_point_field_condition X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [IntegralPolynomialModel.coefficient_height] using Nat.one_le_pow _ _ hX⟩

theorem projective_condition_zero {X B : ℕ} : IntegralPolynomialModel.projective_point_field_condition X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [IntegralPolynomialModel.coefficient_height]⟩

end CommonModulusApproximation_1

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a)

def rational_coordinate_polynomial_2 (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom

def order (i : Fin r) : ℕ := extension_growth (rational_coordinate_polynomial_2 S i) (padic_coordinate_eval S i)

def equation_hasse_deriv_pred_order (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def coordinate_degree_2 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def variable_weight (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def coordinate_degree_1 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, variable_weight S j

def polynomial_degree_limit : ℕ := ∏ j, variable_weight S j

def polynomial_coordinate_1 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  small_range_specialization (equation_hasse_deriv_pred_order S i) (coordinate_degree_2 S i) (variable_weight S i) (coordinate_degree_1 S i)

variable (i : Fin r)

theorem auxiliary_polynomial_ne_zero : rational_coordinate_polynomial_2 S i ≠ 0 :=
  ((S.equation_spec i).1.map _).ne_zero

theorem eval_auxiliary_polynomial_eq_zero : (rational_coordinate_polynomial_2 S i).eval (padic_coordinate_eval S i) = 0 := by
  rw [rational_coordinate_polynomial_2, eval_map]; exact (S.equation_spec i).2.2

theorem one_le_order_of_constant_zero : 1 ≤ order S i := one_le_growth_of_root (auxiliary_polynomial_ne_zero S i)
    (eval_auxiliary_polynomial_eq_zero S i)

theorem order_le_equation_degree : order S i ≤ (S.eqn i).natDegree :=
  (root_multiplicity_le_nat_degree _ _).trans ((S.equation_spec i).1.natDegree_map _).le

theorem one_le_coordinate_degree : 1 ≤ coordinate_degree_2 S i := by
  have := one_le_order_of_constant_zero S i; have := order_le_equation_degree S i; unfold coordinate_degree_2; omega

theorem coeff_shifted_derivative (k : ℕ) : (equation_hasse_deriv_pred_order S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem coordinate_poly_coeff_eq_weight :
    (equation_hasse_deriv_pred_order S i).coeff (coordinate_degree_2 S i) = (variable_weight S i : MvPolynomial (Fin s) ℤ) := by
  have := one_le_order_of_constant_zero S i; have := order_le_equation_degree S i
  rw [coeff_shifted_derivative, coordinate_degree_2, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.equation_spec i).1.coeff_natDegree, mul_one, variable_weight]

theorem coordinate_poly_nat_degree_le : (equation_hasse_deriv_pred_order S i).natDegree ≤ coordinate_degree_2 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := one_le_order_of_constant_zero S i
    rw [coeff_shifted_derivative, coeff_eq_zero_of_natDegree_lt (by unfold coordinate_degree_2 at hk; omega),
        mul_zero]

theorem coordinate_poly_eval_zero :
    (equation_hasse_deriv_pred_order S i).eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i) = 0 := by
  rw [← eval_map, equation_hasse_deriv_pred_order, ← hasseDeriv_map]
  exact hasse_deriv_pred_multiplicity_eval_zero _ _ (auxiliary_polynomial_ne_zero S i) (eval_auxiliary_polynomial_eq_zero S i)

theorem coordinate_poly_derivative_eval_ne_zero :
    (derivative (equation_hasse_deriv_pred_order S i)).eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom
        (padic_coordinate_eval S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, equation_hasse_deriv_pred_order, ← hasseDeriv_map]
  exact derivative_hasse_pred_eval_ne_zero _ _ (auxiliary_polynomial_ne_zero S i) (eval_auxiliary_polynomial_eq_zero S i)

theorem variable_weight_pos : 0 < variable_weight S i := Nat.choose_pos (by have := order_le_equation_degree S i; omega)

theorem total_weight_eq_weight_mul_complement : polynomial_degree_limit S = variable_weight S i * coordinate_degree_1 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem complement_weight_pos : 0 < coordinate_degree_1 S i := Finset.prod_pos fun j _ => variable_weight_pos S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a) (i : Fin r)

theorem total_weight_pos : 0 < polynomial_degree_limit S := Finset.prod_pos fun j _ => variable_weight_pos S j

theorem scaled_padic_coordinate_ne_zero :
    (polynomial_coordinate_1 S i).eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom
        ((polynomial_degree_limit S : ℚ) * padic_coordinate_eval S i) = 0 ∧
    (derivative (polynomial_coordinate_1 S i)).eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom
      ((polynomial_degree_limit S : ℚ) * padic_coordinate_eval S i) ≠ 0 := by
  have hc := small_range_specialization_comp_scaled_variable (equation_hasse_deriv_pred_order S i) (c' := coordinate_degree_1 S i) (one_le_coordinate_degree S i)
    (coordinate_poly_coeff_eq_weight S i) (coordinate_poly_nat_degree_le S i)
  have hK : ((variable_weight S i * coordinate_degree_1 S i : ℕ) : ℚ) = polynomial_degree_limit S := by
    rw [total_weight_eq_weight_mul_complement S i]
  have hN : ((variable_weight S i ^ (coordinate_degree_2 S i - 1) * coordinate_degree_1 S i ^ coordinate_degree_2 S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (variable_weight_pos S i).ne')
        (pow_ne_zero _ (complement_weight_pos S i).ne'))
  unfold polynomial_coordinate_1
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, coordinate_poly_eval_zero, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.exists_embedding_tensor_retraction).toRingHom (padic_coordinate_eval S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (coordinate_poly_derivative_eval_ne_zero S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : IntegralPolynomialModel.RationalShadowApproximation X b s r a) (i : Fin r)

theorem nested_power_le_cubic_power {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem variable_weight_le_pow (hX : 2 ≤ X) : variable_weight S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.equation_spec i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem prod_variable_weight_le_pow (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, variable_weight S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => variable_weight_le_pow S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem specialized_coeff_projective_bound (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    IntegralPolynomialModel.projective_point_field_condition X ((b + 2) ^ 3) ((polynomial_coordinate_1 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have exists_weighted_homogeneous_monic_relation := (S.equation_spec i).2.1.1
  have ho := one_le_order_of_constant_zero S i
  have ho' := order_le_equation_degree S i
  rw [polynomial_coordinate_1, scaled_monic_polynomial_coefficient]
  split_ifs with h1 h2
  · exact projective_condition_one hX1
  · have hk : k < coordinate_degree_2 S i := lt_of_le_of_ne h1 h2
    unfold coordinate_degree_2 at hk h1
    set e := variable_weight S i ^ (coordinate_degree_2 S i - 1 - k) * coordinate_degree_1 S i ^ (coordinate_degree_2 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (equation_hasse_deriv_pred_order S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeff_shifted_derivative]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine projective_condition_const_mul _ _ ((S.equation_spec i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (nested_power_le_cubic_power hX1)
    have h_le_6741 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have h_diff_20 : coordinate_degree_2 S i ≤ b := (Nat.sub_le _ _).trans exists_weighted_homogeneous_monic_relation
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (variable_weight_le_pow S i hX) _).trans (Nat.pow_le_pow_right h_le_6741 (by omega))
    · exact (Nat.pow_le_pow_left (prod_variable_weight_le_pow S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ h_le_6741) (by omega))
  · exact projective_condition_zero

end Bounds

end has_algebraic_relation

open has_algebraic_relation in
theorem exists_algebraic_relation : has_algebraic_relation := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have h_le_6741 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have wed_100 : ∀ i, (((S.scale * (polynomial_degree_limit S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (polynomial_degree_limit S : ℚ) * padic_coordinate_eval S i := fun i => by
    simp only [padic_coordinate_eval]; push_cast; ring
  let S' : IntegralPolynomialModel.RationalShadowApproximation X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * polynomial_degree_limit S
      scale_ne_zero_and_abs_le := ⟨mul_ne_zero S.scale_ne_zero_and_abs_le.1 (Nat.cast_ne_zero.2 (total_weight_pos S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.scale_ne_zero_and_abs_le.2 (prod_variable_weight_le_pow S hX hr _)).trans
            (le_trans ?_ (nested_power_le_cubic_power hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ h_le_6741))))
              h_le_6741⟩
      eqn := polynomial_coordinate_1 S
      equation_spec := fun i => ⟨small_range_specialization_monic _ _ _ _,
        ⟨(nat_degree_small_range_specialization_le _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.equation_spec i).2.1.1.trans hB)),
          specialized_coeff_projective_bound S i hX hr⟩, by rw [wed_100]; exact (scaled_padic_coordinate_ne_zero S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (scaled_padic_coordinate_ne_zero S i).2
  rwa [← wed_100] at this

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
