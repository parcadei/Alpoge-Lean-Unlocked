import P.CoreHypotheses_M83913
import P.ExistsCharacterKerGeIdeal_M68875
import P.AlgebraHomAeval_M05210
import P.DerivationAevalEq_M16776
import P.ExistsMulMemOfMapMem_M42303
import P.FiniteAevalExtension_M16470

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open MvPolynomial w_arith.PolynomialLinearAlgebra_1.Genus_1 DifferentialIntegration.is_search_approximation
open scoped LaurentSeries

section Abstract
variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem polynomial_relation_degree_independence {a : ℕ} (y z : A) (F : MvPolynomial (Fin 2) L)
    (exists_det_difference_representation : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G)
    (hFa : F.coeff (Finsupp.single 1 a) ≠ 0) (q : Fin a → Polynomial L)
    (hq : ∑ k, Polynomial.aeval y (q k) * z ^ (k : ℕ) = 0) : ∀ k, q k = 0 := by
  classical
  set G : MvPolynomial (Fin 2) L := ∑ k : Fin a, Polynomial.toMvPolynomial 0 (q k) * X 1 ^ (k : ℕ) with h_loc_7129
  have hG : aeval ![y, z] G = 0 := by
    simpa [G, map_sum, aeval_toMvPolynomial] using hq
  obtain ⟨Q, hQ⟩ := exists_det_difference_representation G hG
  have h_loc_21260 : ∀ p : Polynomial L, degreeOf 1 (Polynomial.toMvPolynomial (0 : Fin 2) p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (by rw [hp, hq]; simp))
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
        Polynomial.toMvPolynomial_X]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_pow_of_ne _ (by decide)]))
  by_contra eva_108
  push Not at eva_108
  obtain ⟨k₀, hk₀⟩ := eva_108
  have hne_106 : G ≠ 0 := by
    intro h0
    have hφ := congrArg (aeval (R := L) ![(Polynomial.C Polynomial.X : Polynomial (Polynomial L)), Polynomial.X]) h0
    rw [map_zero] at hφ
    have hc := congrArg (fun P : Polynomial (Polynomial L) => P.coeff k₀) hφ
    have hC : ∀ p : Polynomial L,
        Polynomial.aeval (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) p = Polynomial.C p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, map_add]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [G, map_sum, map_mul, map_pow, aeval_toMvPolynomial, aeval_X, Polynomial.finsetSum_coeff,
      Matrix.cons_val_zero, Matrix.cons_val_one, hC, Polynomial.coeff_C_mul_X_pow] at hc
    apply hk₀
    rw [Finset.sum_eq_single k₀] at hc
    · simpa using hc
    · intro k _ hk
      split_ifs with h
      · exact absurd (Fin.ext h).symm hk
      · rfl
    · simp
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hne_106 hQ
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hFa
  have h1 := degreeOf_mul_eq (n := (1 : Fin 2)) hF0 h_ne_zero_368
  have h_diff_80 := monomial_le_degreeOf 1 (mem_support_iff.2 hFa)
  rw [← hQ] at h1
  have h_loc_19712 : degreeOf 1 G ≤ a - 1 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [h_loc_21260, zero_add]
    refine (degreeOf_le_iff.2 fun m hm => ?_)
    rw [X_pow_eq_monomial, support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    · simp only [Finset.mem_singleton] at hm
      subst hm
      simp
      omega
  simp at h_diff_80
  have := k₀.pos
  omega

private theorem finite_plane_algebra_rank_bound {a : ℕ} (y z : A) (F : MvPolynomial (Fin 2) L)
    (exists_det_difference_representation : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G)
    (hFa : F.coeff (Finsupp.single 1 a) ≠ 0) [IsDomain A] [Module.Finite (Algebra.adjoin L {y}) A]
    (hrank : Module.finrank (Algebra.adjoin L {y}) A = a) (x : A) :
    ∃ c : Polynomial L, c ≠ 0 ∧ Polynomial.aeval y c * x ∈ (aeval (R := L) ![y, z]).range := by
  classical
  let v : Option (Fin a) → A := fun o => o.elim x (fun k => z ^ (k : ℕ))
  have h_linIndep_60 : ¬ LinearIndependent (Algebra.adjoin L {y}) v := fun h => by
    have := h.fintype_card_le_finrank
    simp [hrank] at this
  obtain ⟨c', hc', i, hi⟩ := Fintype.not_linearIndependent_iff.1 h_linIndep_60
  have hR : ∀ r : Algebra.adjoin L {y}, ∃ p : Polynomial L, Polynomial.aeval y p = r := fun r => by
    have h : (r : A) ∈ (Polynomial.aeval (R := L) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact r.2
    exact h
  choose p hp using hR
  rw [Fintype.sum_option] at hc'
  simp only [v, Option.elim, Subalgebra.smul_def, smul_eq_mul] at hc'
  by_cases h0 : c' none = 0
  · exfalso
    rw [h0, ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hq := polynomial_relation_degree_independence y z F exists_det_difference_representation hFa (fun k => p (c' (some k))) (by simpa [hp] using hc')
    cases i with
    | none => exact hi h0
    | some k => exact hi (Subtype.ext (by rw [← hp (c' (some k)), hq k, map_zero]; rfl))
  · refine ⟨p (c' none), fun h => h0 (Subtype.ext (by rw [← hp, h, map_zero]; rfl)), ?_⟩
    rw [hp, eq_neg_of_add_eq_zero_left hc']
    refine ⟨-∑ k : Fin a, Polynomial.toMvPolynomial 0 (p (c' (some k))) * X 1 ^ (k : ℕ), ?_⟩
    simp [hp, aeval_toMvPolynomial]

private theorem finite_range_of_map_mem_finset (y z : A) [Module.Finite (Algebra.adjoin L {y}) A] :
    Module.Finite (aeval (R := L) ![y, z]).range A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Algebra.adjoin L {y}) (M := A)
  have hle : Algebra.adjoin L {y} ≤ (aeval (R := L) ![y, z]).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨X 0, by simp⟩)
  have key : ∀ x ∈ Submodule.span (Algebra.adjoin L {y}) (s : Set A),
      x ∈ Submodule.span (aeval (R := L) ![y, z]).range (s : Set A) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span hw
    | zero => exact zero_mem _
    | add u w _ _ hu hw => exact add_mem hu hw
    | smul r w _ hw =>
      have e : r • w = (⟨r, hle r.2⟩ : (aeval (R := L) ![y, z]).range) • w := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hw
  exact ⟨⟨s, eq_top_iff.2 fun x _ => key x (hs ▸ Submodule.mem_top)⟩⟩

end Abstract

theorem search_approximation_of_effective_form : recursive_bound_condition := by
  intro hS L _ _ g a b C y z F wed_100 ha hb hab hy hz hrel
  classical
  have com_102 : ∀ G : MvPolynomial (Fin 2) L, (aeval ![y, z] G : C.ring).1 = aeval ![y.1, z.1] G := by
    intro G
    have e : (fun i => C.ring.val (![y, z] i)) = ![y.1, z.1] := by
      funext i
      fin_cases i <;> rfl
    rw [← Subalgebra.val_apply, comp_aeval_apply, e]
  have hF : aeval ![y, z] F = 0 := Subtype.ext (by rw [com_102]; exact hrel.1)
  have exists_det_difference_representation : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G := fun G hG =>
    ((hS.relation L a b y.1 z.1 ha hb hab hy hz).2.2.1 F G hrel (by rw [← com_102, hG]; rfl))
  have hFa : F.coeff (Finsupp.single 1 a) ≠ 0 := by
    have h0 := hrel.2 (Finsupp.single 1 a)
    have hnot : Finsupp.single 1 a ∉ (F - X 1 ^ a + X 0 ^ b).support := fun hm => by
      have := h0 hm
      simp at this
    rw [MvPolynomial.mem_support_iff, not_not] at hnot
    have eva_108 : (Finsupp.single (0 : Fin 2) b) ≠ Finsupp.single 1 a := by
      intro h
      have := congrArg (fun f => f 0) h
      simp at this
      omega
    intro h
    simp [MvPolynomial.coeff_X_pow, h, eva_108] at hnot
  obtain ⟨h_finite_135, hrank⟩ := ((hS.polynomial_linear_independence L g C.ring).2 C wed_100 rfl).2.2 a y hy ha
  have hfin := finite_range_of_map_mem_finset (L := L) y z
  have hft : Algebra.FiniteType L C.ring := by
    rw [← Subalgebra.fg_iff_finiteType, ((hS.core_identity_2 L g C wed_100).2.2.2.1)]
    exact ⟨(Finset.Iic (4 * g + 1)).image C.f, by simp⟩
  have : IsNoetherianRing C.ring := Algebra.FiniteType.isNoetherianRing L C.ring
  have h_loc_8430 := finite_plane_algebra_rank_bound y z F exists_det_difference_representation hFa hrank
  have hyc : ∀ t : L, y ≠ algebraMap L C.ring t := by
    intro t h
    have h1 := congrArg (fun w : C.ring => w.1.coeff (-(a : ℤ))) h
    rw [hy.1] at h1
    change (1 : L) = (algebraMap L L⸨X⸩ t).coeff (-(a : ℤ)) at h1
    rw [algebra_map_eq_single_zero_3, HahnSeries.coeff_single_of_ne (by omega)] at h1
    exact one_ne_zero h1
  have exists_ad_nilpotent_eigenvector_of_row_pairings := fun J blo_104 => FieldIdeal.exists_character_ker_ge_ideal (L := L) (A := C.ring) J blo_104
  refine ⟨MvPolynomialUnivariate.plane_curve_finite_presentation y z F exists_det_difference_representation hF hfin exists_ad_nilpotent_eigenvector_of_row_pairings, fun χ => ?_⟩
  rw [MvPolynomialMap.pderiv_ne_zero_iff y z F exists_det_difference_representation hF χ]
  exact ⟨PolynomialSpecialization_19.fraction_field_of_common_denominators y z hyc h_loc_8430 χ,
    MvPolynomialTotalDegree.finite_aeval_extension y z hfin exists_ad_nilpotent_eigenvector_of_row_pairings χ⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
