import Mathlib
import P.LocalCongruenceOfIntertwining_M88791
import P.PolynomialNormMulLe_M72770
import P.SumPullbackEqOfBilinearFormEq_M10597

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E.PolynomialInterpolation

open MvPolynomial residue_matrix_condition_6.G

noncomputable section

theorem exists_bounded_int_relation {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, coefficient_weight (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := residue_matrix_condition_6.G.exists_bounded_int_relation_of_rat_relation ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using height_cons_one_le_sum, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact wed_100 x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def nested_coefficient_vector {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem truncated_coefficient_apply {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    nested_coefficient_vector T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold nested_coefficient_vector; rw [Finsupp.onFinset_apply]

theorem truncation_complexity_le_sum {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    coefficient_weight (nested_coefficient_vector T P) ≤ ∑ i ∈ Finset.range T, coefficient_complexity (P.coeff i) := by
  classical
  unfold coefficient_weight coefficient_complexity
  calc ∑ x ∈ (nested_coefficient_vector T P).support, ((nested_coefficient_vector T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((nested_coefficient_vector T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold nested_coefficient_vector; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [truncated_coefficient_apply, if_pos (Finset.mem_range.mp hi)]

theorem coefficient_complexity_zero {n : ℕ} : coefficient_complexity (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [coefficient_complexity]

theorem sum_coeff_complexity_le_support {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, coefficient_complexity (P.coeff i) ≤ ∑ i ∈ P.support, coefficient_complexity (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, coefficient_complexity (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, coefficient_complexity (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, coefficient_complexity (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, coefficient_complexity_zero]

theorem complexity_const_le {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    coefficient_weight (nested_coefficient_vector T (Polynomial.C p)) ≤ coefficient_complexity p := by
  refine le_trans (truncation_complexity_le_sum T _) (le_trans (sum_coeff_complexity_le_support T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem complexity_monomial_mul_le {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    coefficient_weight (nested_coefficient_vector T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, coefficient_complexity (P.coeff k) := by
  refine le_trans (truncation_complexity_le_sum T _) ?_
  have h_loc_5629 : ∀ i, coefficient_complexity ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then coefficient_complexity (P.coeff (i - i')) else 0 := by
    intro i
    rw [coeff_monomial_mul_1]
    split_ifs
    · refine le_trans (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _) ?_
      rw [WeierstrassCoordinates_2.coefficient_complexity_monomial]; simp
    · simp [coefficient_complexity_zero]
  refine le_trans (Finset.sum_le_sum fun i _ => h_loc_5629 i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then coefficient_complexity (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then coefficient_complexity (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, coefficient_complexity (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := sum_coeff_complexity_le_support T P

def PadicIsometricAction {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (selected_indices_1 (n := n) z0 ×ˢ Finset.range T).sigma supp

def coordinate_polynomial_family {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem coeff_monomial_mul_eq_mul {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [coeff_monomial_mul_1, coeff_monomial_mul_1]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem coeff_selected_sum {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ selected_indices_1 (n := n) z0, coordinate_polynomial_family T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ PadicIsometricAction z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [PadicIsometricAction, Finset.sum_sigma, Finset.sum_product]
  simp only [coordinate_polynomial_family, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact coeff_monomial_mul_eq_mul _ _ _ _ _ _

theorem coeff_polynomial_of_support {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (coordinate_polynomial_family T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [coordinate_polynomial_family, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem coeff_sum_binary_monomials {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem total_degree_sum_monomial_le {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem card_support_le_of_homogeneous {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := exponent_le_total_degree_of_mem_support_1 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_mul_congr_left {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem coeff_constant_linear_combination {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem polynomial_relation_degree_bound_1 (n z0 T' ω padic_field_derivation h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → polynomial_variable_condition_1 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ padic_field_derivation)
    (h_loc_7738 : ∀ ι, coefficient_complexity (Ψ ι) ≤ 2 ^ h)
    (h_loc_5131 : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, coefficient_complexity ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ selected_indices_1 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (padic_field_derivation + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ padic_field_derivation + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ selected_indices_1 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h_loc_4258 : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let h_loc_7744 : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let h_loc_16383 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have h_loc_13970 : ∀ j : Fin n, z0 ≤ j.val → polynomial_variable_condition_1 j ((h_loc_7744 j).coeff 0) := by
    intro j hj
    obtain ⟨⟨wed_100, hc⟩, hd⟩ := hL j hj
    simp only [h_loc_7744, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact wed_100
    · rw [h_loc_4258, coeff_map]; simpa using hc
    · rw [h_loc_4258]; exact hd
  have hlo_171 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((h_loc_7744 j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [h_loc_7744, Polynomial.coeff_map, h_loc_4258]; exact hω j hj i hi
  have h_loc_3757 : ∀ ι, (h_loc_16383 ι).totalDegree ≤ padic_field_derivation := by intro ι; simp only [h_loc_16383, h_loc_4258]; exact hΨ ι
  have h_mem_680 : T' * (∏ j ∈ selected_indices_1 (n := n) z0, ((h_loc_7744 j).coeff 0).totalDegree) *
      (padic_field_derivation + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [h_loc_7744, Polynomial.coeff_map, h_loc_4258]; exact hcard
  obtain ⟨exists_homogeneous_polynomial_over_algebra, h_ne_zero_327, local_transform_compatibility, h_arg_12324, h_arg_1440⟩ := relation_coeff_variable_criterion ℚ n z0 T' ω padic_field_derivation h_loc_7744 I h_loc_16383 h_loc_13970 hlo_171 h_loc_3757 h_mem_680
  obtain ⟨ι₀, h_inj_177⟩ := Function.ne_iff.mp h_ne_zero_327
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((local_transform_compatibility p.1).coeff p.2).support
  let valuation_test_family := PadicIsometricAction z0 T' supp
  let col : I ⊕ valuation_test_family → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => nested_coefficient_vector T' (Polynomial.C (Ψ ι)))
      (fun t => nested_coefficient_vector T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have h_mem_2350 : ∀ t ∈ valuation_test_family, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [valuation_test_family, PadicIsometricAction, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mem_selected_indices] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, coefficient_weight (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (complexity_const_le T' _) (h_loc_7738 ι)
    · exact le_trans (complexity_monomial_mul_le T' _ _ _) (h_loc_5131 _ (h_mem_2350 t.1 t.2).1)
  let matrix_relation_of_mem : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((local_transform_compatibility t.1.1).coeff t.1.2).coeff t.2
  let aeval_eq_zero_iff_of_prime_relation : I ⊕ valuation_test_family → ℚ := Sum.elim exists_homogeneous_polynomial_over_algebra (fun t => -matrix_relation_of_mem t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_loc_6704 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, aeval_eq_zero_iff_of_prime_relation k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [aeval_eq_zero_iff_of_prime_relation, col, Sum.elim_inl, Sum.elim_inr, truncated_coefficient_apply]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, h_loc_6704, Polynomial.map_C]
      rw [Finset.sum_coe_sort valuation_test_family (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -matrix_relation_of_mem t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ selected_indices_1 (n := n) z0, coordinate_polynomial_family T' supp matrix_relation_of_mem j * h_loc_7744 j).coeff i) =
          ((∑ j ∈ selected_indices_1 (n := n) z0, local_transform_compatibility j * h_loc_7744 j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_mul_congr_left; intro k hk
        rw [coeff_polynomial_of_support, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (h_arg_1440 i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', coeff_selected_sum, coeff_constant_linear_combination] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [h_loc_16383, h_loc_7744, valuation_test_family, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := exists_bounded_int_relation h col (Sum.inl ι₀) hn ⟨aeval_eq_zero_iff_of_prime_relation, by simpa [aeval_eq_zero_iff_of_prime_relation] using h_inj_177, hrel⟩
  let eq_of_adic_matrix_bounds : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ valuation_test_family then w (Sum.inr ⟨x, hx⟩) else 0
  have h_loc_8777 : ∀ t : valuation_test_family, eq_of_adic_matrix_bounds t.1 = w (Sum.inr t) := fun t => by simp [eq_of_adic_matrix_bounds, t.2]
  have blo_104 : Fintype.card (I ⊕ valuation_test_family) ≤ Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [valuation_test_family, PadicIsometricAction]
    rw [Finset.card_sigma]
    calc ∑ p ∈ selected_indices_1 (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ selected_indices_1 (n := n) z0 ×ˢ Finset.range T', (padic_field_derivation + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply card_support_le_of_homogeneous
          exact le_trans (h_arg_12324 p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (selected_indices_1 (n := n) z0).card * T' * (padic_field_derivation + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (padic_field_derivation + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (padic_field_derivation + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul blo_104 (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    coordinate_polynomial_family T' supp (fun x => -eq_of_adic_matrix_bounds x), ?_, ?_, ?_⟩
  · intro wed_100; exact hw0 (by simpa using congrFun wed_100 ι₀)
  · intro j i
    rw [coeff_polynomial_of_support]
    split_ifs
    · exact total_degree_sum_monomial_le _ _ _ (fun s hs => le_trans (le_totalDegree hs) (h_arg_12324 j i))
    · simp
  · intro j i mon
    rw [coeff_polynomial_of_support]
    split_ifs
    · rw [coeff_sum_binary_monomials]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ valuation_test_family
        · simp only [eq_of_adic_matrix_bounds, dif_pos hx]; exact hbound _
        · simp only [eq_of_adic_matrix_bounds, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, truncated_coefficient_apply, if_pos hi, ← h_loc_8777] at hG
    rw [Finset.sum_coe_sort valuation_test_family (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => eq_of_adic_matrix_bounds t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_constant_linear_combination, coeff_selected_sum]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end residue_matrix_condition_6.E.PolynomialInterpolation

namespace residue_matrix_condition_6.E

theorem number_field_valuation_condition_holds_21 : residue_matrix_condition_6.E.bounded_polynomial_relation_mod_power := by
  intro n z0 T' ω padic_field_derivation h Rel I _ Ψ hL hω hΨ h_loc_7738 h_loc_5131 hcard
  exact residue_matrix_condition_6.E.PolynomialInterpolation.polynomial_relation_degree_bound_1 n z0 T' ω padic_field_derivation h Rel I Ψ hL hω hΨ h_loc_7738 h_loc_5131 hcard

end residue_matrix_condition_6.E
