import P.IsFractionFieldImage_M77875

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open MvPolynomial
variable {σ : Type}

private theorem coefficient_height_eq_explicit_height (P : MvPolynomial σ ℤ) : coefficient_height P = ExplicitBounds_1.coefficient_height P := rfl

theorem monomial_substitution_degree_and_height {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, projective_point_field_condition X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      coefficient_height (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [coefficient_height_eq_explicit_height, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (ExplicitBounds_1.coefficient_height_mul_le _ _).trans ?_
    rw [ExplicitBounds_1.coefficient_height_nat_cast]
    refine Nat.mul_le_mul_left _ ((ExplicitBounds_1.coefficient_height_prod_le _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (ExplicitBounds_1.coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem polynomial_growth_principle_1 : intermediate_field_integrality_2 := by
  intro σ X a b P P' hX
  have h_loc_24386 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right h_loc_24386 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (ExplicitBounds_1.coefficient_height_neg P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc ExplicitBounds_1.coefficient_height (P + P') ≤ X ^ max a b + X ^ max a b :=
          (ExplicitBounds_1.coefficient_height_add_le _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right h_loc_24386 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right h_loc_24386 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (ExplicitBounds_1.coefficient_height_mul_le _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (ExplicitBounds_1.coefficient_height_sum_le_2 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds_1.coefficient_height (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [ExplicitBounds_1.coefficient_height_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = coefficient_height P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (ExplicitBounds_1.nat_le_pow_of_two_le hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((monomial_substitution_degree_and_height Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (ExplicitBounds_1.coefficient_height_sum_le_2 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds_1.coefficient_height (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (monomial_substitution_degree_and_height Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_loc_24386 (hm m hm')))
        _ = coefficient_height P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem nat_pow_le_pow_of_le {X X' b b' : ℕ} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow h_loc_12064 (hX.trans h_loc_12064) hb

theorem projective_point_field_condition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hb : b ≤ b') : projective_point_field_condition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩

theorem bounded_integral_polynomial.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_integral_polynomial X b q) (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') : bounded_integral_polynomial X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_loc_12064 hb⟩

def RationalShadowApproximation.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation X b s r a) (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X')
    (hb : b ≤ b') : RationalShadowApproximation X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb),
    fun i j => (S.inv.2.2.2 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  scale := S.scale
  scale_ne_zero_and_abs_le := ⟨S.scale_ne_zero_and_abs_le.1, S.scale_ne_zero_and_abs_le.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  eqn := S.eqn
  equation_spec := fun i => ⟨(S.equation_spec i).1, (S.equation_spec i).2.1.mono hX h_loc_12064 hb, (S.equation_spec i).2.2⟩

theorem dedekind_norm_condition_holds_2 : shadow_and_coordinate_bounds_mono :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_loc_12064 hb => ⟨S.mono (by omega) h_loc_12064 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_loc_12064 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_loc_12064 hκ, he⟩⟩

end ExplicitBounds_1.IntegralPolynomialModel
