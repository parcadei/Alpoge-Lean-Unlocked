module

public import P.InvariantSiegelFamily_M34407

public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

namespace quot_of_size_of_alg_of_size

variable {σ : Type}

def sum_nat_abs_coeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_norm_eq_sum_of_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    sum_nat_abs_coeff P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem polynomial_height_add_le_3 (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeff (P + Q) ≤ sum_nat_abs_coeff P + sum_nat_abs_coeff Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    coeff_norm_eq_sum_of_support_subset P _ Finset.subset_union_left, coeff_norm_eq_sum_of_support_subset Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem polynomial_height_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_height_add_le_3 _ _).trans (Nat.add_le_add_left ih _)

theorem monomial_height_eq_nat_abs (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_nat_abs_coeff]
  · simp [sum_nat_abs_coeff, support_monomial, hc]

theorem polynomial_height_mul_le_2 (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeff (P * Q) ≤ sum_nat_abs_coeff P * sum_nat_abs_coeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (polynomial_height_sum_le_2 _ _).trans ?_
  unfold sum_nat_abs_coeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (polynomial_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, monomial_height_eq_nat_abs, Int.natAbs_mul]

theorem polynomial_height_one_1 : sum_nat_abs_coeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', monomial_height_eq_nat_abs]
  rfl

theorem polynomial_height_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : sum_nat_abs_coeff (P ^ k) ≤ sum_nat_abs_coeff P ^ k := by
  induction k with
  | zero => simp [polynomial_height_one_1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_height_mul_le_2 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (h : g ≤ g') : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change sum_nat_abs_coeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [polynomial_height_one_1]
  exact Nat.one_le_two_pow

theorem bounded_mul_pow {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : Bounded_1 g c) (ha : Bounded_1 g a) (m : ℕ) :
    Bounded_1 (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change sum_nat_abs_coeff (c * a ^ m) ≤ _
  refine (polynomial_height_mul_le_2 _ _).trans ((Nat.mul_le_mul hc.2 ((polynomial_height_pow_le _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem bounded_coeff_option_equiv_left {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded_1 g H) (k : ℕ) :
    Bounded_1 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  constructor
  · by_cases hk : k ≤ H.totalDegree
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_optionEquivLeft_add_le ℤ σ H k hk).trans hH.1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans_lt (Nat.lt_of_not_le hk)
  · refine le_trans ?_ hH.2
    have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) := by
      intro d d' h
      ext i
      simpa using DFunLike.congr_fun h (some i)
    change ∑ d ∈ _, _ ≤ _
    simp_rw [optionEquivLeft_coeff_coeff]
    rw [← Finset.sum_image (f := fun u => (H.coeff u).natAbs) (fun d _ d' _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
    exact mem_support_iff.mpr hd

theorem nat_degree_option_equiv_le {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded_1 g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem height_bound_integral_normalization {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded_1 g H) :
    height_polynomial_bound (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := nat_degree_option_equiv_le hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact bounded_of_variable_or_constant _
  · refine effective_form_bound_mono (bounded_mul_pow (bounded_coeff_option_equiv_left hH k)
      (bounded_coeff_option_equiv_left hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem eval_two_option_equiv_left_eq_aeval_1 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem int_aeval_injective_of_algebraic_independent (E : FinitelyIndexedField) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have exists_strip_exp_power : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(exists_strip_exp_power 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (exists_strip_exp_power 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem exists_fraction_lift_of_mem_gen (E : FinitelyIndexedField) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (int_aeval_injective_of_algebraic_independent E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (int_aeval_injective_of_algebraic_independent E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem integral_root_of_monic_eval_zero (E : FinitelyIndexedField) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := exists_fraction_lift_of_mem_gen E hx
  have hφ : ∀ r, IsFractionRing.lift (int_aeval_injective_of_algebraic_independent E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (int_aeval_injective_of_algebraic_independent E)
  have h_loc_19735 : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (int_aeval_injective_of_algebraic_independent E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, h_loc_19735⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact h_loc_19735
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end quot_of_size_of_alg_of_size

open quot_of_size_of_alg_of_size in
theorem intermediate_field_integrality_holds : intermediate_integrality_of_lift_subfield := by
  intro G G' hL scaled_root_bound E g x hcard hx hxs
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hxs
  have hψ := int_aeval_injective_of_algebraic_independent E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    h_ne_zero_173 ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (eval_two_option_equiv_left_eq_aeval_1 E.y x H).trans h_loc_17913
  have exists_weighted_homogeneous_monic_relation : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, h_arg_13116, hq⟩ := integral_root_of_monic_eval_zero E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul exists_weighted_homogeneous_monic_relation _ x).trans (by rw [hPx, mul_zero]))
  have hqb := scaled_root_bound (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (height_bound_integral_normalization h_loc_24104) h_arg_13116
  obtain ⟨hg, hG⟩ := le_lift_of_le_iterate hL g
  exact ⟨q, _, effective_form_bound_mono hqb hG, effective_form_bound_mono (bounded_coeff_option_equiv_left h_loc_24104 _) hg, ha, hq⟩

end w_arith.V.EffectiveForm_1.Pol_100
