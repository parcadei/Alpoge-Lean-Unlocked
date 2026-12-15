module
public import P.WeightedRingFiltration_M32676
public import P.EvalSmulOfHomogeneous_M89460
public import P.VariableMemNegWeight_M20844
public import P.EvalHomogeneousMul_M47695
public import P.DirectionalPolynomialTranslation_M36703
public import P.DirectionalPolynomialTranslation_M72794

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

namespace theta_polynomial_lifting

open MvPolynomial w_arith.V.EffectiveForm_1 polynomial_growth_transfer

private theorem substitution_monomial {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    single_variable_substitution j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have h_mem_588 : single_variable_substitution j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [single_variable_substitution, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : single_variable_substitution j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [single_variable_substitution, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, h_mem_588, hX]

private theorem coeff_single_variable_substitution {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((single_variable_substitution j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [substitution_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem card_support_le_of_homogeneous {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have exists_weighted_homogeneous_monic_relation : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact exists_weighted_homogeneous_monic_relation ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem substitution_coeff_support_card_le {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((single_variable_substitution j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [coeff_single_variable_substitution] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem homogeneous_substitution_weight_bound (hsum : weighted_filtration_polynomial_system_condition) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : WeightedRingFiltration L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((single_variable_substitution j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [coeff_single_variable_substitution]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have exists_weighted_homogeneous_monic_relation : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [exists_weighted_homogeneous_monic_relation] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem weighted_coefficient_sum_bound (hsum : weighted_filtration_polynomial_system_condition) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : WeightedRingFiltration L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam dot_product_ad_eq translated_coordinate_estimate : ℕ) (hc : ∀ i, c i ≤ 2 ^ dot_product_ad_eq) (hl : l ≤ 2 ^ translated_coordinate_estimate)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + dot_product_ad_eq + translated_coordinate_estimate) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + dot_product_ad_eq) translated_coordinate_estimate
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 dot_product_ad_eq := hz (c i) dot_product_ad_eq (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm dot_product_ad_eq lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem coeff_mul_mem (hsum : weighted_filtration_polynomial_system_condition) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : WeightedRingFiltration R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, polynomial_growth_transfer.sum_fin_double_eq_square_add_twice_sum,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem polynomial_family_substitution_bound (hsum : weighted_filtration_polynomial_system_condition) (h_loc_16179 : weighted_polynomial_filtration_extension) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : WeightedRingFiltration L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (h_arg_4892 : P₁.IsHomogeneous n)
        (h_loc_15897 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (single_variable_substitution j₀ P₁) (single_variable_substitution j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := weighted_coefficient_sum_bound hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have h_loc_12140 : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have h_loc_6632 : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (h_loc_15897 i).C_mul _
  obtain ⟨S', -, -, combine_arithmetic_bounds, hout⟩ := h_loc_16179 L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (single_variable_substitution j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine combine_arithmetic_bounds _ _ _ _ (homogeneous_substitution_weight_bound hsum S wt j₀ hF hFc i) ?_
    exact (substitution_coeff_support_card_le j₀ F i).trans ((card_support_le_of_homogeneous hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (coeff_mul_mem hsum S' (wt j₀) n (entry P₁ h_arg_4892 h_loc_12140) (entry _ h_loc_6632 hQ)) β

private theorem exists_separating_invariant_forms (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : TranslationInvariantForms W n ℋ)
    (wed_100 : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (h_arg_3624 : Finset (MvPolynomial (Fin g) L)),
      TranslationInvariantForms (W ⊔ Submodule.span L {v}) (n ^ 2) h_arg_3624 ∧ h_arg_3624.card ≤ n * ℋ.card ∧
        ∀ H' ∈ h_arg_3624, ∃ κ : Fin (n * ℋ.card), H' = w_arith.tower_pairing_criterion.paired_polynomial_family n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let transform_lift_condition_1 : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_loc_6203 : ∀ i, transform_lift_condition_1 i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, transform_lift_condition_1 i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [transform_lift_condition_1]⟩
  have house_zero_2 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (transform_lift_condition_1 i) = 0) ↔ y ∈ w_arith.tower_pairing_criterion.scalar_extension_span
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact translation_invariant_of_mem_span hn W (transform_lift_condition_1 i) (hs.homogeneous _ (h_loc_6203 i))
        (hs.invariant _ (h_loc_6203 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (transform_lift_condition_1 i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine wed_100 (mem_of_scalar_extension_mem_span (Ω := AlgebraicClosure L) W v ((house_zero_2 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • transform_lift_condition_1 j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_loc_6203 j)).C_mul _
  have complex_function_pairing : ∀ κ, w_arith.tower_pairing_criterion.paired_polynomial_family n v (transform_lift_condition_1 i₁) transform_lift_condition_1 κ =
      w_arith.tower_pairing_criterion.directional_polynomial_pair n v (transform_lift_condition_1 i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (w_arith.tower_pairing_criterion.paired_polynomial_family n v (transform_lift_condition_1 i₁) transform_lift_condition_1), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' h_le_7456 => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [complex_function_pairing, sq]
    exact w_arith.tower_pairing_criterion.directional_homogeneity L g n v _ _ (hs.homogeneous _ (h_loc_6203 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := w_arith.tower_pairing_criterion.homogeneous_specialization L g n v _ _ (hs.homogeneous _ (h_loc_6203 i₁)) (hH₂ κ)
    have ti₂ : w_arith.tower_pairing_criterion.invariant_under_translation (H₂ κ) w₀ := by
      unfold w_arith.tower_pairing_criterion.invariant_under_translation
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_loc_6203 j) w₀ hw₀]
    rw [complex_function_pairing]
    exact tower_pairing_criterion_add (hinv.2 w₀ (hs.invariant _ (h_loc_6203 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (w_arith.tower_pairing_criterion.valuation_subring_polynomial_property L (AlgebraicClosure L) g n ℋ.card transform_lift_condition_1 W v i₁
      (fun j => hs.homogeneous _ (h_loc_6203 j)) house_zero_2 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp h_le_7456
    exact ⟨κ, rfl⟩

private theorem map_shear_sum_smul {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : map_of_equiv_add_smul u (∑ i, a i • F i) = ∑ i, a i • map_of_equiv_add_smul u (F i) := by
  simp only [map_of_equiv_add_smul, map_sum, map_smul]

private theorem con_101 (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : TranslationInvariantForms W n ℋ) (wed_100 : v ∉ W) :
    ∃ h_arg_3624 : Finset (MvPolynomial A L), TranslationInvariantForms (W ⊔ Submodule.span L {v}) (n ^ 2) h_arg_3624 ∧
      ∃ l ≤ ℋ.card, h_arg_3624.card ≤ n * l ∧ ∀ H' ∈ h_arg_3624, ∃ (H₁ : MvPolynomial A L)
          (transform_lift_condition_1 : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, transform_lift_condition_1 i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          map_of_equiv_add_smul u H' = Polynomial.resultant (single_variable_substitution j₀ (map_of_equiv_add_smul u H₁))
            (single_variable_substitution j₀ (∑ i, (c i : L) • map_of_equiv_add_smul u (transform_lift_condition_1 i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_loc_2569 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_loc_15264 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact wed_100 (h_loc_15264 ▸ hw)
  obtain ⟨i₁, h_arg_4150, hsF, h_loc_8037, h_arg_6565⟩ := exists_separating_invariant_forms L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (translation_invariant_forms_rename e hs) h_loc_2569
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose transform_lift_condition_1 h_loc_6203 h_arg_9171 using hpre
  refine ⟨h_arg_4150.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans h_loc_8037, fun H' h_le_7456 => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact translation_invariant_forms_rename e.symm hsF
  obtain ⟨root_coordinate_subspace, h_loc_23403, rfl⟩ := Finset.mem_image.mp h_le_7456
  obtain ⟨κ, rfl⟩ := h_arg_6565 root_coordinate_subspace h_loc_23403
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨transform_lift_condition_1 i₁, transform_lift_condition_1, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), h_loc_6203 i₁, h_loc_6203, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have hlo_120 : ∀ H : MvPolynomial A L,
        map_of_equiv_add_smul (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = map_of_equiv_add_smul u H := by
      intro H
      rw [map_add_smul_rename]
      congr 1
      funext j a
      simp
    rw [map_add_smul_rename, w_arith.tower_pairing_criterion.paired_polynomial_family,
      single_variable_substitution_shift_pair (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), map_shear_sum_smul]
    congr 2
    · rw [← h_arg_9171 i₁, hlo_120]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h_arg_9171 i, hlo_120, Nat.cast_pow]

private theorem iterate_bound_add_mul_pow (hB : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem discriminant_error_absorption (hB : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem exists_iterated_growth_bound (hB : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (homogeneous_pred : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => discriminant_error_absorption hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have level_ne_one : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have h_loc_6076 : N * l ≤ G^[1] x := (iterate_bound_add_mul_pow hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (iterate_bound_add_mul_pow hB hG (z N hN) (z N hN)).1
  have ten_101 : (N * l) ^ l ≤ G^[2] x := (iterate_bound_add_mul_pow hB hG h_loc_6076 level_ne_one).2.2
  have h_loc_1546 : N + 1 ≤ G^[2] x := (iterate_bound_add_mul_pow hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (iterate_bound_add_mul_pow hB hG h_loc_1546 (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (iterate_bound_add_mul_pow hB hG (up (z lam homogeneous_pred) (by norm_num)) ten_101).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (iterate_bound_add_mul_pow hB hG s1 (up (z l hl) (by norm_num))).1
  have mul_vec_eq_zero_of_det_ne_zero : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (iterate_bound_add_mul_pow hB hG s2 (up (z N hN) (by norm_num))).1
  have determinant_product_equations_of_pos : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (iterate_bound_add_mul_pow hB hG mul_vec_eq_zero_of_det_ne_zero (up hpc (by norm_num))).1
  have det_102 : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (iterate_bound_add_mul_pow hB hG (up determinant_product_equations_of_pos (by norm_num)) (up hNN (by norm_num))).1
  have dominates_ackermann_of_graded_generators := (iterate_bound_add_mul_pow hB hG (up hNN (by norm_num)) det_102).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up h_loc_6076 (by norm_num), up dominates_ackermann_of_graded_generators (by norm_num)⟩
  rw [sq]
  exact (iterate_bound_add_mul_pow hB hG (z N hN) (z N hN)).2.1

private theorem exists_larger_reduced_system (hB : iterate_and_jump_growth_laws) (hsum : weighted_filtration_polynomial_system_condition) (h_loc_16179 : weighted_polynomial_filtration_extension)
    {G : ℕ → ℕ}
    (hG : Num_100 G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : TranslationInvariantForms ⊥ n ℋ)
    (hng : n ≤ g)
    (h_arg_11269 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (h_arg_3624 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      TranslationInvariantForms (Submodule.span L (v '' ↑s)) N h_arg_3624 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ h_arg_3624.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : WeightedRingFiltration L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (map_of_equiv_add_smul u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ h_arg_3624, ∀ β : J →₀ ℕ, (map_of_equiv_add_smul u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using h_arg_11269, ?_⟩
    intro M J _ K S wt u j η _ _ h_arg_10585 H hH β
    simpa using h_arg_10585 H hH β
  | insert b s hb ih =>
    obtain ⟨N, h_arg_3624, e, hN, h_loc_8005, he, h_le_2509, hcb, hsize⟩ := ih
    obtain ⟨h_arg_2476, h_loc_15670, l, hl, h_le_10, complex_function_pairing⟩ := con_101 L A _ N hN h_arg_3624 (v b) h_loc_8005
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := discriminant_error_absorption hB hG (i := 0) (by simp) (Nat.zero_le _)
    have h_loc_11490 : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have exists_square_parameter_configuration := fun c (hc : c ≤ G^[99 * s.card] g) =>
      exists_iterated_growth_bound hB hG (lam := G^[99 * s.card] g) h_le_2509 (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, h_arg_2476, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have hlo_136 : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [hlo_136]
      exact h_loc_15670
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [h_loc_11490]
      exact (exists_square_parameter_configuration 0 (Nat.zero_le _)).1
    · rw [h_loc_11490]
      exact h_le_10.trans (exists_square_parameter_configuration 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η blo_104 hu h_arg_10585 H hH β
      obtain ⟨H₁, transform_lift_condition_1, c, hH₁, h_loc_6203, hc, hrel⟩ := complex_function_pairing H hH
      rw [hrel J u (j b) (hu b)]
      have h := polynomial_family_substitution_bound hsum h_loc_16179 S wt (j b) N (map_of_equiv_add_smul u H₁) (fun i => map_of_equiv_add_smul u (transform_lift_condition_1 i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (absolute_value_reduction_2.map_equiv_add_smul_homogeneous u (h_loc_8005.homogeneous _ hH₁))
        (fun i => absolute_value_reduction_2.map_equiv_add_smul_homogeneous u (h_loc_8005.homogeneous _ (h_loc_6203 i)))
        (hsize M J K S wt u j η blo_104 hu h_arg_10585 _ hH₁)
            (fun i => hsize M J K S wt u j η blo_104 hu h_arg_10585 _ (h_loc_6203 i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [h_loc_11490]
      exact (exists_square_parameter_configuration _ (blo_104.trans hgx)).2.2

end theta_polynomial_lifting

open theta_polynomial_lifting MvPolynomial in
theorem theta_polynomial_lifting_holds : theta_polynomial_lifting := by
  classical
  intro hB hsum h_loc_16179 G G' h_arg_4951 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := h_arg_4951.1
  obtain ⟨m, h_arg_3624, e, hm, h_loc_8005, he, -, -, hsize⟩ := exists_larger_reduced_system hB hsum h_loc_16179 hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, h_loc_13567⟩ := absolute_value_reduction_2.exists_nonzero_multihomogeneous_eval v a h_loc_8005
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, h_loc_13567, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη h_le_5412 hu h_arg_10585 i
    have h := hsize M J K S wt u j η h_le_5412 hu h_arg_10585 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      absolute_value_reduction_2.coeff_single_eq_eval (absolute_value_reduction_2.map_equiv_add_smul_homogeneous u (h_loc_8005.homogeneous R hR)),
      absolute_value_reduction_2.eval_single_linear_substitution,
      absolute_value_reduction_2.homogeneous_translation_invariance v a (h_loc_8005.homogeneous R hR) (h_loc_8005.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, h_loc_18270, -⟩ := hB G hG
      have h_loc_20630 : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans h_loc_20630).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := h_loc_18270 g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := h_arg_4951.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end Corollaries_1.Curves_1
