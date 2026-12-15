import Mathlib
import P.NoetherianSetSystem_M14070

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C.EllipticFunctionFields

open Polynomial

noncomputable section

variable {r : ℕ}

theorem exists_common_aeval_denominator_1 (t : Fin r → ℂ) (S : Finset (NoetherianSetSystem t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : NoetherianSetSystem t, ∃ exists_coordinate_slice_degree_lt_three : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t exists_coordinate_slice_degree_lt_three.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t exists_coordinate_slice_degree_lt_three.2 = MvPolynomial.aeval t exists_coordinate_slice_degree_lt_three.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, wed_100, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu wed_100
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 wed_100
    by_cases tan_101 : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, tan_101]⟩
    · exact ⟨(p, q), tan_101, by rw [huv]; exact div_mul_cancel₀ _ tan_101⟩
  choose exists_coordinate_slice_degree_lt_three hpq using key
  refine ⟨∏ c ∈ S, (exists_coordinate_slice_degree_lt_three c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (exists_coordinate_slice_degree_lt_three c).2 ∣ ∏ c ∈ S, (exists_coordinate_slice_degree_lt_three c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(exists_coordinate_slice_degree_lt_three c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem cone_condition_of_prime_windows (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [eva_108 a]
  exact h0 (by simp [h1])

theorem evaluation_rational_cast (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : Alg_100)) p = algebraMap ℚ Alg_100 (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance algebraic_numbers_is_algebraic : Algebra.IsAlgebraic ℚ Alg_100 := algebraicClosure.isAlgebraic ℚ ℂ

theorem algebraic_independent_over_algebraic_numbers (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent Alg_100 t :=
  ht.extendScalars Alg_100

theorem exists_quartic_duplication_matrix (t : Fin r → ℂ) (denominator_mul_height_le_prod : AlgebraicIndependent Alg_100 t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (exc_101 : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (NoetherianSetSystem t)[X]) (h_monic_17 : ∀ j, (f j).Monic)
    (scaled_root_bound : ∀ j, aeval (z j) (f j) = 0)
    (h_loc_16179 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → Alg_100, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) Alg_100, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) Alg_100 := MvPolynomial.map (algebraMap ℚ Alg_100) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) Alg_100) := Submonoid.powers h
  let L := Localization M
  let coordinate_valuation_data : MvPolynomial (Fin r) Alg_100 →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) Alg_100 →ₐ[Alg_100] ℂ).toRingHom
  let eventually_eq_chart_transition : MvPolynomial (Fin r) Alg_100 →+* Alg_100 :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : Alg_100)) : MvPolynomial (Fin r) Alg_100 →ₐ[Alg_100] Alg_100).toRingHom
  have h_loc_6894 : coordinate_valuation_data h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap Alg_100 t hq
  have h_loc_13836 : ∀ p : MvPolynomial (Fin r) ℚ,
      coordinate_valuation_data (MvPolynomial.map (algebraMap ℚ Alg_100) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap Alg_100 t p
  have h_loc_437 : ∀ p : MvPolynomial (Fin r) ℚ,
      eventually_eq_chart_transition (MvPolynomial.map (algebraMap ℚ Alg_100) p) = algebraMap ℚ Alg_100 (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ Alg_100) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, evaluation_rational_cast]
  have h_ne_zero_804 : eventually_eq_chart_transition h ≠ 0 := by
    rw [h_def, h_loc_437]
    exact (_root_.map_ne_zero _).2 ha0
  have h_inj_3 : Function.Injective coordinate_valuation_data := denominator_mul_height_le_prod
  have h_loc_1774 : ∀ y : M, IsUnit (coordinate_valuation_data y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (h_loc_6894 ▸ exc_101)).pow k
  have h_le_5357 : ∀ y : M, IsUnit (eventually_eq_chart_transition y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 h_ne_zero_804).pow k
  let ι : L →+* ℂ := IsLocalization.lift h_loc_1774
  let φ : L →+* Alg_100 := IsLocalization.lift h_le_5357
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) Alg_100) L p) = coordinate_valuation_data p := IsLocalization.lift_eq h_loc_1774
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) Alg_100) L p) = eventually_eq_chart_transition p := IsLocalization.lift_eq h_le_5357
  have h_inj_77 : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff h_loc_1774).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [h_inj_3 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (NoetherianSetSystem t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) Alg_100) L h = algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.map (algebraMap ℚ Alg_100) p) := by
    intro j
    have hl : (f j).map (algebraMap (NoetherianSetSystem t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_loc_16179 j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ Alg_100) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ Alg_100) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, h_loc_13836, h_loc_6894] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ exc_101 e1
    obtain ⟨q, hqm, h_loc_3709, h_monic_21⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_monic_17 j).map _)
    refine ⟨q, h_monic_21, by rw [h_loc_3709, (h_monic_17 j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := h_loc_16179 j k
    refine ⟨p, h_inj_77 ?_⟩
    simp only [map_mul, hι, h_loc_13836, h_loc_6894]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs h_monic_21 h_loc_14663 h_loc_3965 h_le_8028 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, h_monic_21 j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, h_loc_3965 j, eval_map, ← aeval_def]
    exact scaled_root_bound j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have h_inj_165 : Function.Injective (algebraMap L A) := fun l l' e =>
    h_inj_77 (congrArg Subtype.val e)
  have h_surj_15 : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.C q), by
    rw [hφ]; simp [eventually_eq_chart_transition]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ h_surj_15
  obtain ⟨Q, h_loc_17785, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 h_inj_165]; exact bot_le)
  haveI := h_loc_17785
  let differential_coefficient_eval : Alg_100 →+* L := (algebraMap (MvPolynomial (Fin r) Alg_100) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (differential_coefficient_eval q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [eventually_eq_chart_transition]
  let ψ : Alg_100 →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp differential_coefficient_eval)
  have h_loc_3620 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (differential_coefficient_eval (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra Alg_100 (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral Alg_100 (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, h_loc_17970⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap Alg_100 (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (h_loc_3620 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, h_loc_17970, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Alg_100)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* Alg_100 := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, h_loc_3620])
  let int_matrix_to_rat : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (int_matrix_to_rat j), fun j => ?_, fun P hP => ?_⟩
  ·
    have h_loc_8439 : aeval (int_matrix_to_rat j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (int_matrix_to_rat j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, h_loc_3965 j, eval_map, ← aeval_def]
      exact scaled_root_bound j
    have coordinate_height_bound_one : ((qs j).map φ).eval (s (int_matrix_to_rat j)) = 0 := by
      have spe_100 := congrArg s h_loc_8439
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at spe_100
      rw [eval_map]
      exact spe_100
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ Alg_100) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := h_le_8028 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, h_loc_437] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, h_arg_297⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((h_monic_21 j).map φ)
    refine ⟨g, h_arg_297, by rw [hgd, (h_monic_21 j).natDegree_map, h_loc_14663 j], ?_⟩
    rw [show ((s (int_matrix_to_rat j) : Alg_100) : ℂ) = algebraMap Alg_100 ℂ (s (int_matrix_to_rat j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, coordinate_height_bound_one, map_zero]
  ·
    let isa_101 : Alg_100 →+* A := (algebraMap L A).comp differential_coefficient_eval
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.X i))) int_matrix_to_rat
    have e0 : MvPolynomial.eval₂ isa_101 v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ isa_101 v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [coordinate_valuation_data]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [coordinate_valuation_data]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have aev_102 : s.comp isa_101 = RingHom.id Alg_100 := RingHom.ext fun q => by
      change s (algebraMap L A (differential_coefficient_eval q)) = q
      rw [hsL, hφc]
    rw [aev_102] at e1
    have e2 := congrArg (algebraMap Alg_100 ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap Alg_100 ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) Alg_100) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [eventually_eq_chart_transition]
    | inr j => rfl

def extend_rational_polynomial (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) Alg_100 :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ Alg_100)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem aeval_inverse_relation (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (extend_rational_polynomial r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [extend_rational_polynomial, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end EllipticFunctionArithmetic.C.EllipticFunctionFields

namespace EllipticFunctionArithmetic.C

open Polynomial

theorem exists_small_kernel_vector : exists_small_kernel_vector_3 := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have denominator_mul_height_le_prod := EllipticFunctionFields.algebraic_independent_over_algebraic_numbers t ht
  set w : ℂ := (aeval x b)⁻¹ with h_arg_482
  have hxi : IsIntegral (NoetherianSetSystem t) x := hx.isIntegral
  have hβ : IsAlgebraic (NoetherianSetSystem t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (NoetherianSetSystem t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (NoetherianSetSystem t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (NoetherianSetSystem t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (NoetherianSetSystem t)[X] := fun j => minpoly (NoetherianSetSystem t) (z j)
  obtain ⟨hq, exc_101, hS⟩ := EllipticFunctionFields.exists_common_aeval_denominator_1 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := EllipticFunctionFields.cone_condition_of_prime_windows t hq exc_101
  have h_loc_16179 : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', exists_weighted_homogeneous_monic_relation, hP⟩ := EllipticFunctionFields.exists_quartic_duplication_matrix t denominator_mul_height_le_prod hq a exc_101 ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) h_loc_16179
  have h_le_2070 : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, h_arg_297, hgd, hg0⟩ := exists_weighted_homogeneous_monic_relation j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ h_arg_297 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (h_le_2070 0).trans hdx, (h_le_2070 1).trans hdy, fun P hP0 => ?_⟩
  · intro analytic_polynomial_condition_of_special_linear
    have e := hP (EllipticFunctionFields.extend_rational_polynomial r b) (by
      rw [EllipticFunctionFields.aeval_inverse_relation]
      simp [z, w, hb])
    rw [EllipticFunctionFields.aeval_inverse_relation] at e
    simp [analytic_polynomial_condition_of_special_linear] at e
  · have wed_100 : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, wed_100]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem minimal_polynomial_algebra_condition : intermediate_field_evaluation_condition := minpoly_condition_of_small_kernel exists_small_kernel_vector

end EllipticFunctionArithmetic.C
