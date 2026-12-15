import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.ModularRingConditionHolds_M22680
import P.PolynomialNormMulLe_M72770
import P.ExistsColumnChoiceForDetProduct_M62630
import P.IntegralMulShiftBound_M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

noncomputable section

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem value_direct_sum_ge_log_card {R : Type*} [CommSemiring R] [Algebra R CyclotomicBaseField] (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hd : ∀ r : R, d (algebraMap R CyclotomicBaseField r) = 0) (η : Fin 10 → CyclotomicBaseField) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem derivation_int_cast_zero (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (r : ℤ) : d (algebraMap ℤ CyclotomicBaseField r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem vars_pderiv_subset_1 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, h_arg_2580⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at h_arg_2580 ⊢
    rw [Finsupp.add_apply]; omega

theorem derivation_aeval_eq_aeval_pderiv (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (k : Fin 10) (hk : k.val < z)
    (hd : derivation_coordinate_condition z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ digit_indices z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [value_direct_sum_ge_log_card d (derivation_int_cast_zero d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have h_loc_6635 : j.val < z := by
        have := hp hj; simp only [digit_indices, Finset.mem_filter] at this; exact this.2
      rw [hd j h_loc_6635, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem derivation_coordinate_formula (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (hG : cyclotomic_coordinate_condition z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (hd : derivation_coordinate_condition z η d i) (hd' : derivation_coordinate_condition z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (cyclotomic_coordinate_field z η) CyclotomicBaseField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (cyclotomic_coordinate_field z η) CyclotomicBaseField
  apply residue_matrix_condition_6.G.WeierstrassExtensions.derivation_ext_of_formally_unramified ℚ (cyclotomic_coordinate_field z η) CyclotomicBaseField d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' exceptional_indices z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] in
theorem range_restriction_eq_image (z : ℕ) (η : Fin 10 → CyclotomicBaseField) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' exceptional_indices z := by
  ext x; simp [exceptional_indices]

theorem derivation_rat_cast_zero (D : Derivation ℤ CyclotomicBaseField CyclotomicBaseField) (q : ℚ) : D (algebraMap ℚ CyclotomicBaseField q) = 0 := by
  have hden : ((q.den : ℕ) : CyclotomicBaseField) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : CyclotomicBaseField) * algebraMap ℚ CyclotomicBaseField q = ((q.num : ℤ) : CyclotomicBaseField) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def exists_derivation_over_algebraic_extension (D : Derivation ℤ CyclotomicBaseField CyclotomicBaseField) : Derivation ℚ CyclotomicBaseField CyclotomicBaseField :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, derivation_rat_cast_zero D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem extended_derivation_apply (D : Derivation ℤ CyclotomicBaseField CyclotomicBaseField) (x : CyclotomicBaseField) : exists_derivation_over_algebraic_extension D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_coordinate_derivation_1 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (hG : cyclotomic_coordinate_condition z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField, derivation_coordinate_condition z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → CyclotomicBaseField := fun i => η i.1
  let RationalSymplecticTransport := Algebra.adjoin ℚ (Set.range x)
  let parity_subring := IntermediateField.adjoin ℚ (Set.range x)
  have h_loc_13710 : FiniteDimensional parity_subring CyclotomicBaseField := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) CyclotomicBaseField
    rw [range_restriction_eq_image]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] RationalSymplecticTransport := hind.aevalEquiv
  let PointedDifferentialAlgebra : Derivation ℚ RationalSymplecticTransport RationalSymplecticTransport :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := residue_matrix_condition_6.G.modular_ring_condition_holds ℤ RationalSymplecticTransport parity_subring (nonZeroDivisors RationalSymplecticTransport) (PointedDifferentialAlgebra.restrictScalars ℤ)
  obtain ⟨number_field_extension_property, matrix_geometry_eq, -⟩ := residue_matrix_condition_6.G.modular_field_property ℤ parity_subring CyclotomicBaseField D1
  refine ⟨exists_derivation_over_algebraic_extension number_field_extension_property, fun j hj => ?_⟩
  rw [extended_derivation_apply]
  have h_loc_3516 : η j = algebraMap parity_subring CyclotomicBaseField (algebraMap RationalSymplecticTransport parity_subring (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : RationalSymplecticTransport) : CyclotomicBaseField)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [h_loc_3516, matrix_geometry_eq, hD1]
  have h2 : (PointedDifferentialAlgebra.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : RationalSymplecticTransport) : CyclotomicBaseField) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E

theorem arithmetic_valuation_condition_holds_3 : exists_unique_coordinate_derivation := by
  intro F _ _ CyclotomicBaseField _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := ValuedExtension_3.exists_coordinate_derivation_1 z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => ValuedExtension_3.derivation_coordinate_formula z δ ξ m η hG i d' d hd' hd⟩

end residue_matrix_condition_6.E

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

noncomputable section

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

abbrev minpoly_eq_of_monic_irreducible (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem normalized_polynomial_evaluation (η : Fin 10 → CyclotomicBaseField) (p : MvPolynomial (Fin 10) ℤ) : aeval η (minpoly_eq_of_monic_irreducible p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem total_degree_minpoly_transform (p : MvPolynomial (Fin 10) ℤ) : (minpoly_eq_of_monic_irreducible p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem total_degree_pderiv_le_2 {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((residue_matrix_condition_6.G.WeierstrassCoordinates_2.sum_exponents_tsub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

def subset_polynomial (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem subset_polynomial_factorization (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    subset_polynomial m T = subset_polynomial m (T \ S) * subset_polynomial m S := by
  classical
  unfold subset_polynomial; rw [Finset.prod_sdiff h]

theorem total_degree_subset_polynomial (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : IndicatorDecomposition z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ selected_indices_1 z) : (subset_polynomial m S).totalDegree ≤ δ * S.card := by
  unfold subset_polynomial
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [selected_indices_1, Finset.mem_filter] at this; exact this.2
  exact (total_degree_pderiv_le_2 j (m j)).trans (hT j hz).2.1

theorem partial_derivative_relation_of_aeval_zero (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (η : Fin 10 → CyclotomicBaseField) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ rank_preserving_evaluation_bound j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := value_direct_sum_ge_log_card d (derivation_int_cast_zero d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem triangular_derivation_recurrence (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10) (hT : IndicatorDecomposition z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : derivation_coordinate_condition z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((selected_indices_1 z).filter (· ≤ j)).card ∧
      aeval η (subset_polynomial m ((selected_indices_1 z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((selected_indices_1 z).filter (· ≤ j)).card ∧
      aeval η (subset_polynomial m ((selected_indices_1 z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases h_loc_6635 : j.val < z
    · have hS : (selected_indices_1 z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, subset_polynomial, Finset.prod_empty, map_one, one_mul, hd j h_loc_6635, aeval_C]
      split_ifs <;> simp
    · push_neg at h_loc_6635
      set T := (selected_indices_1 z).filter (· < j) with h_arg_14208
      have h_loc_10535 : j ∉ T := by simp [T]
      have h_le_2559 : (selected_indices_1 z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨val_151, valuation_condition_of_analytic_hypotheses⟩
          rcases lt_or_eq_of_le valuation_condition_of_analytic_hypotheses with h | h
          · exact Or.inr ⟨val_151, h⟩
          · exact Or.inl h
        · rintro (h | ⟨val_151, valuation_condition_of_analytic_hypotheses⟩)
          · subst h; exact ⟨h_loc_6635, le_refl _⟩
          · exact ⟨val_151, le_of_lt valuation_condition_of_analytic_hypotheses⟩
      have hsub : ∀ k : Fin 10, k < j → (selected_indices_1 z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, selected_indices_1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have h_mem_563 : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((selected_indices_1 z).filter (· ≤ k)).card ∧
          aeval η (subset_polynomial m ((selected_indices_1 z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! BoundedAnalyticChart h_le_5417 h_arg_8615 using h_mem_563
      have hrel := partial_derivative_relation_of_aeval_zero d η j (m j) (hT j h_loc_6635).1.1.1 (hm j h_loc_6635)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        minpoly_eq_of_monic_irreducible (pderiv k (m j)) * minpoly_eq_of_monic_irreducible (subset_polynomial m (T \ (selected_indices_1 z).filter (· ≤ k))) * BoundedAnalyticChart k, ?_, ?_⟩
      · rw [totalDegree_neg, h_le_2559, Finset.card_insert_of_notMem h_loc_10535]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := total_degree_subset_polynomial z δ m hT (T \ (selected_indices_1 z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (selected_indices_1 z).filter (· ≤ k)).card + δ * ((selected_indices_1 z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (total_degree_pderiv_le_2 k (m j)).trans (hT j h_loc_6635).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [total_degree_minpoly_transform, total_degree_minpoly_transform]
        have h4 := h_le_5417 k hkj
        nlinarith
      · rw [h_le_2559, subset_polynomial, Finset.prod_insert h_loc_10535, ← subset_polynomial, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [subset_polynomial_factorization m (hsub k hkj), map_mul, map_mul, map_mul, normalized_polynomial_evaluation, normalized_polynomial_evaluation, ← h_arg_8615 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E

open MvPolynomial

theorem polynomial_relation_principle_1 : cleared_derivative_degree_bound := by
  classical
  intro F _ _ CyclotomicBaseField _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, continuous_matrix_eq, differential_eq⟩ := ValuedExtension_3.triangular_derivation_recurrence z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (selected_indices_1 z).filter (· ≤ j) ⊆ selected_indices_1 z := Finset.filter_subset _ _
  refine ⟨ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.subset_polynomial m (selected_indices_1 z \ (selected_indices_1 z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [ValuedExtension_3.total_degree_minpoly_transform]
    have h1 := ValuedExtension_3.total_degree_subset_polynomial z δ m hT (selected_indices_1 z \ (selected_indices_1 z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (selected_indices_1 z \ (selected_indices_1 z).filter (· ≤ j)).card + δ * ((selected_indices_1 z).filter (· ≤ j)).card =
        δ * (selected_indices_1 (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (selected_indices_1 (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (selected_indices_1 (n := 10) z)
    have h4 : δ * (selected_indices_1 (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (ValuedExtension_3.subset_polynomial m (selected_indices_1 z)) * d (η j) = _
    rw [ValuedExtension_3.subset_polynomial_factorization m hsub, map_mul, map_mul, ValuedExtension_3.normalized_polynomial_evaluation, mul_assoc, differential_eq]

end residue_matrix_condition_6.E

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

noncomputable section

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem regularity_polynomial_degree_le_three : (residue_matrix_condition_6.real_regularity_at ℤ).totalDegree ≤ 3 := by
  unfold residue_matrix_condition_6.real_regularity_at residue_matrix_condition_6.weierstrass_coordinates_1 residue_matrix_condition_6.weierstrass_index_2
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def theta_relation_polynomial (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (residue_matrix_condition_6.real_regularity_at ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (residue_matrix_condition_6.real_regularity_at ℤ)

def bounded_lattice_pairs_of_mem (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ten_input_auxiliary_polynomial z m * theta_relation_polynomial lam

theorem total_degree_theta_relation_le_six (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : polynomial_pair_degree_condition_1 δ lam mu) :
    (theta_relation_polynomial lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (residue_matrix_condition_6.G.effective_valuation_condition_holds (Fin 5) (Fin 10) (residue_matrix_condition_6.real_regularity_at ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (residue_matrix_condition_6.G.effective_valuation_condition_holds (Fin 5) (Fin 10) (residue_matrix_condition_6.real_regularity_at ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := regularity_polynomial_degree_le_three
  omega

theorem auxiliary_polynomial_degree_le (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : IndicatorDecomposition z δ m) :
    (ten_input_auxiliary_polynomial z m).totalDegree ≤ 10 * δ := by
  have h := total_degree_subset_polynomial z δ m hT (selected_indices_1 z) (subset_refl _)
  have h3 : (selected_indices_1 (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (selected_indices_1 (n := 10) z)
  have h4 : δ * (selected_indices_1 (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem total_degree_factor_polynomial_le (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : polynomial_pair_degree_condition_1 δ lam mu)
    (hT : IndicatorDecomposition z δ m) : (bounded_lattice_pairs_of_mem z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (auxiliary_polynomial_degree_le z δ m hT) (total_degree_theta_relation_le_six δ lam mu hL))

theorem eval_determinant_product_eq_aeval (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) :
    eva_110 z lam m η = aeval η (bounded_lattice_pairs_of_mem z lam m) := by
  unfold eva_110 bounded_lattice_pairs_of_mem theta_relation_polynomial
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem derivation_bound_of_indicator_decomposition (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (d : Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : IndicatorDecomposition z δ m) (hG : cyclotomic_coordinate_condition z δ ξ m η) (hΔ : aeval η (ten_input_auxiliary_polynomial z m) ≠ 0)
    (hi : i.val < z) (hd : derivation_coordinate_condition z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (ten_input_auxiliary_polynomial z m) * d (aeval η X) = aeval η A := by
  choose h_arg_11074 h_arg_546 h_arg_2044 using residue_matrix_condition_6.E.polynomial_relation_principle_1 F CyclotomicBaseField z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * h_arg_11074 j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (total_degree_pderiv_le_2 j X) (h_arg_546 j))
  · rw [value_direct_sum_ge_log_card d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← h_arg_2044 j]; ring

end

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E

open MvPolynomial

theorem triangular_polynomial_condition : differential_generators_derivation_shift := by
  intro F _ _ CyclotomicBaseField _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m) ≠ 0 := by rwa [← ValuedExtension_3.eval_determinant_product_eq_aeval]
  have hΔ : aeval η (ten_input_auxiliary_polynomial z m) ≠ 0 := by
    intro h; apply hu'; rw [ValuedExtension_3.bounded_lattice_pairs_of_mem, map_mul, h, zero_mul]
  have pairwise_disjoint_1 := ValuedExtension_3.total_degree_factor_polynomial_le z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨extend_with_witnesses, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨extend_with_witnesses + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-extend_with_witnesses, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨extend_with_witnesses, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨extend_with_witnesses * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m)) c
      rw [ValuedExtension_3.total_degree_minpoly_transform] at this
      have h2 : c * (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, ValuedExtension_3.normalized_polynomial_evaluation, ← ValuedExtension_3.eval_determinant_product_eq_aeval, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨SiegelGeometry, h_arg_7361, h_arg_4460⟩ := ValuedExtension_3.derivation_bound_of_indicator_decomposition z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨is_admissible_matrix, h_arg_5618, h_arg_4272⟩ := ValuedExtension_3.derivation_bound_of_indicator_decomposition z δ ξ m η d i hδ hT hG hΔ hi hd
      (ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m))
    rw [ValuedExtension_3.total_degree_minpoly_transform] at h_arg_5618
    rw [ValuedExtension_3.normalized_polynomial_evaluation, ← ValuedExtension_3.eval_determinant_product_eq_aeval] at h_arg_4272
    have h_mem_425 := ValuedExtension_3.total_degree_theta_relation_le_six δ lam mu hL
    refine ⟨ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m) * ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.theta_relation_polynomial lam) * SiegelGeometry -
      C (k : ℚ) * G * ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.theta_relation_polynomial lam) * is_admissible_matrix, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [ValuedExtension_3.total_degree_minpoly_transform, ValuedExtension_3.total_degree_minpoly_transform]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [ValuedExtension_3.total_degree_minpoly_transform, totalDegree_C]
        nlinarith
    · have hUV : eva_110 z lam m η = aeval η (ten_input_auxiliary_polynomial z m) * aeval η (ValuedExtension_3.theta_relation_polynomial lam) := by
        rw [ValuedExtension_3.eval_determinant_product_eq_aeval, ValuedExtension_3.bounded_lattice_pairs_of_mem, map_mul]
      set u := eva_110 z lam m η with h_arg_6372
      set a := aeval η G
      set Δ' := aeval η (ten_input_auxiliary_polynomial z m)
      set v := aeval η (ValuedExtension_3.theta_relation_polynomial lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, ValuedExtension_3.normalized_polynomial_evaluation,
        ValuedExtension_3.normalized_polynomial_evaluation, ← ValuedExtension_3.eval_determinant_product_eq_aeval, aeval_C, ← h_arg_4460, ← h_arg_4272, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have wed_100 : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have h_loc_5966 : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← h_arg_6372, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← h_arg_6372, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end residue_matrix_condition_6.E

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

noncomputable section

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

theorem cyclotomic_uniformizer_estimate_1 (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField)
    (hP : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ CyclotomicBaseField c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (cyclotomic_coordinate_field_2 z η)).injective).mpr hc)

theorem cartier_parameters_nonneg (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (nu : AddValuation CyclotomicBaseField (WithTop ℤ))
    (π : CyclotomicBaseField) (hP : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ CyclotomicBaseField c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [cyclotomic_uniformizer_estimate_1 z η w nu π hP c hc]

theorem uniformizer_specialization (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField) (hP : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) :
    ∀ x ∈ cyclotomic_parameter_algebra z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' exceptional_indices z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases h_loc_11716 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ cyclotomic_coordinate_field_2 z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact residue_matrix_condition_6.G.DedekindDomains_1.valuation_algebra_map_nonneg (κ := cyclotomic_coordinate_field_2 z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact cartier_parameters_nonneg z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem cyclotomic_factor_valuation_bound (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField) (hG : cyclotomic_coordinate_condition z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField)
    (hP : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    residue_matrix_condition_6.G.DedekindDomains_1.valuation_nonneg_of_integral nu (cyclotomic_parameter_algebra z η) (uniformizer_specialization z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact cartier_parameters_nonneg z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem exists_integral_multiple_preserving_degree (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ matrix_transformation_group : MvPolynomial (Fin 10) ℤ, minpoly_eq_of_monic_irreducible matrix_transformation_group = C (b : ℚ) * G ∧
      matrix_transformation_group.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have analytic_polynomial_condition_of_special_linear : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨matrix_transformation_group, h_iff_52⟩ := hmem
  refine ⟨b, analytic_polynomial_condition_of_special_linear, matrix_transformation_group, h_iff_52, ?_⟩
  rw [← total_degree_minpoly_transform]
  show (map (algebraMap ℤ ℚ) matrix_transformation_group).totalDegree ≤ _
  rw [h_iff_52]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E

open MvPolynomial

theorem valuation_condition_of_auxiliary_bounds (h5 : valuation_aeval_upper_bound) : two_sided_valuation_bound := by
  intro F _ _ CyclotomicBaseField _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ h_le_170
  obtain ⟨G, h_loc_19712, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m) ≠ 0 := by rwa [← ValuedExtension_3.eval_determinant_product_eq_aeval]
  have ha0 : aeval η G ≠ 0 := by intro h; apply h_le_170; rw [h, zero_div]
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, matrix_transformation_group, h_iff_52, h_arg_9469⟩ := ValuedExtension_3.exists_integral_multiple_preserving_degree G
  have h_loc_24586 : aeval η matrix_transformation_group = (b : CyclotomicBaseField) * aeval η G := by
    rw [← ValuedExtension_3.normalized_polynomial_evaluation, h_iff_52, map_mul, aeval_C]; simp
  have h_ne_zero_153 : aeval η matrix_transformation_group ≠ 0 := by
    rw [h_loc_24586]; exact mul_ne_zero (Int.cast_ne_zero.mpr analytic_polynomial_condition_of_special_linear) ha0
  have hnb : nu (b : CyclotomicBaseField) = 0 := by
    have := ValuedExtension_3.cyclotomic_uniformizer_estimate_1 z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr analytic_polynomial_condition_of_special_linear)
    simpa using this
  have hA := h5 F CyclotomicBaseField z δ (30 * δ * 20) ξ m η matrix_transformation_group w hw hδ (by omega) hT hG (h_arg_9469.trans h_loc_19712) h_ne_zero_153 nu π hP
  rw [h_loc_24586, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := residue_matrix_condition_6.G.DedekindDomains_1.val_eq_hom nu ha0
  have harnack_imaginary_part : 0 ≤ a := by
    have := ValuedExtension_3.cyclotomic_factor_valuation_bound z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have polynomial_differentiation : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F CyclotomicBaseField z δ (10 * δ + 6) ξ m η (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m) w hw hδ (by omega) hT hG
    (ValuedExtension_3.total_degree_factor_polynomial_le z δ lam mu m hL hT) hu' nu π hP
  rw [← ValuedExtension_3.eval_determinant_product_eq_aeval] at hB
  obtain ⟨c, hc⟩ := residue_matrix_condition_6.G.DedekindDomains_1.val_eq_hom nu hu
  have hc1 : 0 ≤ c := by
    have := ValuedExtension_3.cyclotomic_factor_valuation_bound z δ ξ m η hG w hw nu π hP (ValuedExtension_3.minpoly_eq_of_monic_irreducible (ValuedExtension_3.bounded_lattice_pairs_of_mem z lam m))
    rw [ValuedExtension_3.normalized_polynomial_evaluation, ← ValuedExtension_3.eval_determinant_product_eq_aeval, hc] at this; exact_mod_cast this
  have nor_101 : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have h_loc_14917 : nu (eva_110 z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [residue_matrix_condition_6.G.DedekindDomains_1.val_aeval_div nu ha h_loc_14917 (pow_ne_zero _ hu)]
  have has_deriv_at_linear_mul_difference : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have power_growth_estimate_of_le_pow : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have h_loc_8981 : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((twenty_seventh_power_bound δ : ℕ) : ℤ) := by
    unfold twenty_seventh_power_bound; exact_mod_cast n1
  have h_loc_19741 : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((twenty_seventh_power_bound δ : ℕ) : ℤ) := by
    unfold twenty_seventh_power_bound; exact_mod_cast power_growth_estimate_of_le_pow
  constructor
  · exact_mod_cast (show -((twenty_seventh_power_bound δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((twenty_seventh_power_bound δ : ℕ) : ℤ) by omega)

end residue_matrix_condition_6.E

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

noncomputable section

variable {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

def iterate_polynomial_operators (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem iterated_pderiv_cons (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    iterate_polynomial_operators (k :: L) p = pderiv k (iterate_polynomial_operators L p) := rfl

theorem iterated_partial_sum (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    iterate_polynomial_operators L (∑ x ∈ s, f x) = ∑ x ∈ s, iterate_polynomial_operators L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [iterated_pderiv_cons, ih, map_sum]; rfl

theorem vars_iterated_partial_subset (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (iterate_polynomial_operators L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (vars_pderiv_subset_1 k _).trans ih

def list_exponent_vector (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem finsupp_list_eq_count (L : List (Fin 10)) (k : Fin 10) : list_exponent_vector L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + list_exponent_vector L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def DifferentialHeightData (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem differential_height_cons (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    DifferentialHeightData (k :: L) β = DifferentialHeightData L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold DifferentialHeightData
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem iterated_pderiv_monomial_1 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    iterate_polynomial_operators L (monomial β c) = monomial (β - list_exponent_vector L) (c * DifferentialHeightData L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [iterated_pderiv_cons, ih, pderiv_monomial, differential_height_cons]
    have he : β - list_exponent_vector L - Finsupp.single k 1 = β - list_exponent_vector (k :: L) := by
      ext j
      show β j - list_exponent_vector L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - list_exponent_vector (k :: L) j
      rw [finsupp_list_eq_count, finsupp_list_eq_count, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, finsupp_list_eq_count]
    congr 1
    ring

def iterated_cyclotomic_operator (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (L : List (Fin 10)) (x : CyclotomicBaseField) : CyclotomicBaseField :=
  L.foldr (fun k y => d k y) x

theorem iterated_derivation_zero_1 (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField) (L : List (Fin 10)) : iterated_cyclotomic_operator d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (iterated_cyclotomic_operator d L 0) = 0; rw [ih, map_zero]

theorem iterated_derivation_vanishes (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (h_loc_16134 : ∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i) (lv : CyclotomicBaseField)
    (exists_det_difference_representation : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ digit_indices z) :
    iterated_cyclotomic_operator d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (iterate_polynomial_operators L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (iterated_cyclotomic_operator d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, exists_det_difference_representation k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [derivation_aeval_eq_aeval_pderiv z η (d k) k hk (h_loc_16134 k hk) _ ((vars_iterated_partial_subset L _).trans (hp i)), iterated_pderiv_cons, mul_comm]

end

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E.ValuedExtension_3

theorem uniform_period_estimate (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    scaled_adjoint_representation_bound δ + 1 + valuation_size_bound_1 z δ 1 * (2 * (δ ^ 2 * scaled_adjoint_representation_bound δ) + valuation_size_bound_1 z δ 1) + scaled_adjoint_representation_bound δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have h_loc_1644 : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : scaled_adjoint_representation_bound δ ≤ δ ^ 14 := by
    unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h_le_3817 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := h_loc_1644 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : scaled_adjoint_representation_bound δ + 1 ≤ δ ^ 15 := by omega
  have hlo_156 : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : valuation_size_bound_1 z δ 1 ≤ δ ^ 166 := by
    unfold valuation_size_bound_1
    have a1 : (scaled_adjoint_representation_bound δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (scaled_adjoint_representation_bound δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (scaled_adjoint_representation_bound δ * 1 + 1) ^ z * (scaled_adjoint_representation_bound δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul hlo_156 (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := h_loc_1644 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * scaled_adjoint_representation_bound δ) + valuation_size_bound_1 z δ 1 ≤ δ ^ 167 := by
    have evr_100 : δ ^ 2 * scaled_adjoint_representation_bound δ ≤ δ ^ 16 :=
      calc δ ^ 2 * scaled_adjoint_representation_bound δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have blm_100 := h_loc_1644 16 17 rfl
    have def_100 := hp 17 166 (by norm_num)
    have par_102 := h_loc_1644 166 167 rfl
    omega
  have hE : valuation_size_bound_1 z δ 1 * (2 * (δ ^ 2 * scaled_adjoint_representation_bound δ) + valuation_size_bound_1 z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have curve_point_vanishing_of_fiber_hypotheses := h_loc_1644 333 334 rfl
  have integer_ring_criterion_of_saturation := h_loc_1644 334 335 rfl
  have curve_point_bound_of_auxiliary_bounds := hp 335 20000 (by norm_num)
  omega

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E.ValuedExtension_3

open MvPolynomial

theorem coordinate_derivation_expansion_1 (h5 : indicator_homogeneous_relation) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (CyclotomicBaseField : Type) [Field CyclotomicBaseField]
    [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField)
    (hδ : 1024 ≤ δ) (hS : coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m) (hG : cyclotomic_coordinate_condition z δ ξ m η)
    (h_loc_16134 : ∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i)
    (exists_det_difference_representation : ∀ i : Fin 10, i.val < z → d i (cyclotomic_coordinate_map lam η 0) = 0) :
    ∃ compatible_residue_maps : Polynomial ℤ, compatible_residue_maps ≠ 0 ∧ Polynomial.aeval (y 0) compatible_residue_maps = 0 ∧ compatible_residue_maps.natDegree ≤ scaled_adjoint_representation_bound δ ∧
      ∀ n, (compatible_residue_maps.coeff n).natAbs ≤ algebraic_coordinate_condition z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, mul_vec_mem_kernel⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (residue_matrix_condition_6.G.WeierstrassCoordinates_2.coefficient_complexity_one_le.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have h_loc_19213 : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => exists_det_difference_representation i hi
  have hsum : ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_loc_6635 : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j h_loc_6635, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have eva_108 : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨h_ne_zero_720, h_ne_zero_1056⟩ := eva_108
  obtain ⟨α, h_loc_24356, h_arg_5713⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨h_ne_zero_720, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, h_ne_zero_1056⟩⟩
  obtain ⟨ist_101, -, h_arg_11263⟩ := Finset.mem_biUnion.mp h_loc_24356
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := h_arg_5713 β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have h_loc_8258 : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b ist_101).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, h_arg_11263, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb ist_101).1 hkv
    simpa [digit_indices] using this
  set L := (Finsupp.toMultiset α).toList with h_loc_21268
  have h_loc_18314 : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have h_loc_23182 : ∀ k ∈ L, k.val < z := by
    intro k hk; apply h_loc_8258; rw [← h_loc_18314]; exact (List.count_pos_iff.mpr hk).ne'
  have pri_108 := iterated_derivation_vanishes z η d h_loc_16134 lv h_loc_19213 L h_loc_23182 b (fun i => (hb i).1)
  rw [hsum, iterated_derivation_zero_1] at pri_108
  have hpd : ∀ i, iterate_polynomial_operators L (b i) = C ((b i).coeff α * DifferentialHeightData L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [iterated_partial_sum, Finset.sum_eq_single α]
    · rw [iterated_pderiv_monomial_1, show α - list_exponent_vector L = 0 by ext k; simp [finsupp_list_eq_count, h_loc_18314]]
      rfl
    · intro β hβ eva_108
      have hW : DifferentialHeightData L β = 0 := by
        by_contra hcon
        apply eva_108 (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold DifferentialHeightData
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [h_loc_18314]; exact hk)]; rfl
      rw [iterated_pderiv_monomial_1, hW, mul_zero, monomial_zero]
    · intro hα
      rw [iterated_pderiv_monomial_1, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have h_ne_zero_699 : DifferentialHeightData L α ≠ 0 := by
    unfold DifferentialHeightData
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [h_loc_18314 k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have h_le_6154 : ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), (((b i).coeff α : ℤ) : CyclotomicBaseField) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at pri_108
    have h' : ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), (((b i).coeff α : ℤ) : CyclotomicBaseField) * ((DifferentialHeightData L α : ℤ) : CyclotomicBaseField) * lv ^ i.val =
        ((DifferentialHeightData L α : ℤ) : CyclotomicBaseField) * ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), (((b i).coeff α : ℤ) : CyclotomicBaseField) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← pri_108] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr h_ne_zero_699))
  have h_lt_377 : aeval η (∑ i : Fin (scaled_adjoint_representation_bound δ + 1), C (((b i).coeff α : ℤ) : ℚ) * minpoly_eq_of_monic_irreducible (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, normalized_polynomial_evaluation, eq_ratCast, Rat.cast_intCast]
    exact h_le_6154
  have h_loc_8315 := hG.2.2.2.2.2.2 _ h_lt_377
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, normalized_polynomial_evaluation, hy0, eq_ratCast, Rat.cast_intCast] at h_loc_8315
  refine ⟨∑ i : Fin (scaled_adjoint_representation_bound δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff ist_101.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single ist_101 (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp h_arg_11263) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact h_loc_8315
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < scaled_adjoint_representation_bound δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end residue_matrix_condition_6.E.ValuedExtension_3

namespace residue_matrix_condition_6.E

theorem number_field_bound_of_polynomial_condition (h5 : indicator_homogeneous_relation) : coordinate_bound_of_derivation_vanishing := by
  intro F _ _ y q z δ ξ lam mu m CyclotomicBaseField _ _ η d hδ hS hG h_loc_16134 exists_det_difference_representation
  have hz : z ≤ 10 := hS.1
  obtain ⟨compatible_residue_maps, h_loc_6482, hPz, exists_weighted_homogeneous_monic_relation, hcb⟩ :=
    ValuedExtension_3.coordinate_derivation_expansion_1 h5 F y q z δ ξ lam mu m CyclotomicBaseField η d hδ hS hG h_loc_16134 exists_det_difference_representation
  have hh := residue_matrix_condition_6.G.modular_logarithmic_bound F compatible_residue_maps (y 0) h_loc_6482 hPz
  set K := scaled_adjoint_representation_bound δ with hK
  set E := valuation_size_bound_1 z δ 1 * (2 * (δ ^ 2 * K) + valuation_size_bound_1 z δ 1) with hE
  have h_loc_15717 : algebraic_coordinate_condition z δ 1 (δ ^ 2) = 2 ^ E := by unfold algebraic_coordinate_condition; rfl
  have hnorm : residue_matrix_condition_6.G.place_polynomial_value compatible_residue_maps ≤ 2 ^ (K + 1 + E) := by
    unfold residue_matrix_condition_6.G.place_polynomial_value
    calc ∑ i ∈ compatible_residue_maps.support, (compatible_residue_maps.coeff i).natAbs ≤ ∑ i ∈ compatible_residue_maps.support, algebraic_coordinate_condition z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = compatible_residue_maps.support.card * algebraic_coordinate_condition z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * algebraic_coordinate_condition z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [h_loc_15717]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have h_le_5243 : Real.log (residue_matrix_condition_6.G.place_polynomial_value compatible_residue_maps) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ residue_matrix_condition_6.G.place_polynomial_value compatible_residue_maps := residue_matrix_condition_6.G.NumberFieldHeights.one_le_place_polynomial_value compatible_residue_maps h_loc_6482
    have h2 : (residue_matrix_condition_6.G.place_polynomial_value compatible_residue_maps : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h_le_6487 : Real.log (compatible_residue_maps.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
  have hfin : K + 1 + E + K ≤ reindexed_weighted_element δ := by
    unfold reindexed_weighted_element; exact ValuedExtension_3.uniform_period_estimate z δ hz hδ
  calc affineHeight_1 (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add h_le_5243 h_le_6487
    _ ≤ (reindexed_weighted_element δ : ℝ) := by exact_mod_cast hfin

end residue_matrix_condition_6.E
