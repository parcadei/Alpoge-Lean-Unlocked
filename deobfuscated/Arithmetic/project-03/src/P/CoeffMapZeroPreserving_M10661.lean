module
public import P.PrimeLocalProjector_M02036

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem reduction_eq_residue_of_le_one (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    prime_local_projector w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem prime_local_projector_eq_zero_iff (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    prime_local_projector w x = 0 ↔ w x < 1 := by
  rw [reduction_eq_residue_of_le_one w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem prime_local_projector_zero (w : Valuation Φ ℝ≥0) : prime_local_projector w 0 = 0 :=
  (prime_local_projector_eq_zero_iff w (by simp)).2 (by simp)

private theorem prime_local_projector_one_1 (w : Valuation Φ ℝ≥0) : prime_local_projector w 1 = 1 := by
  rw [reduction_eq_residue_of_le_one w (by simp)]
  exact map_one _

private theorem projector_add (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x + y) = prime_local_projector w x + prime_local_projector w y := by
  rw [reduction_eq_residue_of_le_one w ((w.map_add x y).trans (max_le hx hy)), reduction_eq_residue_of_le_one w hx, reduction_eq_residue_of_le_one w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem local_projector_mul (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x * y) = prime_local_projector w x * prime_local_projector w y := by
  rw [reduction_eq_residue_of_le_one w ((map_mul w x y).trans_le (mul_le_one' hx hy)), reduction_eq_residue_of_le_one w hx, reduction_eq_residue_of_le_one w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem prime_projector_neg (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    prime_local_projector w (-x) = -prime_local_projector w x := by
  rw [reduction_eq_residue_of_le_one w ((Valuation.map_neg w x).trans_le hx), reduction_eq_residue_of_le_one w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def map_coefficients {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem coeff_map_zero_preserving {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (map_coefficients f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [map_coefficients, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem aeval_eq_sum_of_support_subset {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem residue_mem_subfield (w : Valuation Φ ℝ≥0) (c : E) :
    prime_local_projector w (algebraMap E Φ c) ∈ residue_subfield w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [prime_local_projector, dif_neg h]
    exact zero_mem _

private def residue_constant_1 (w : Valuation Φ ℝ≥0) (c : E) : residue_subfield w (Set.range (algebraMap E Φ)) :=
  ⟨prime_local_projector w (algebraMap E Φ c), residue_mem_subfield E w c⟩

private theorem residue_constant_zero (w : Valuation Φ ℝ≥0) : residue_constant_1 E w 0 = 0 :=
  Subtype.ext (show prime_local_projector w (algebraMap E Φ 0) = 0 by rw [map_zero, prime_local_projector_zero])

private def valuation_residue_subfield (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ prime_local_projector w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, local_projector_mul w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, prime_local_projector_one_1]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, projector_add w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, prime_local_projector_zero]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, prime_projector_neg w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : prime_local_projector w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, prime_local_projector_zero]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((prime_local_projector_eq_zero_iff w he).2 h))
    have eva_108 : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← local_projector_mul w hi.le he, map_inv₀, inv_mul_cancel₀ eva_108, prime_local_projector_one_1]

private theorem exists_integral_residue_representative (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ residue_subfield w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ prime_local_projector w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : residue_subfield w (Set.range (algebraMap E Φ)) ≤ valuation_residue_subfield E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem projector_aeval_integral (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ prime_local_projector w (aeval t P) = aeval (prime_local_projector w ∘ t) (map_coefficients (residue_constant_1 E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, h_arg_2900⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [aeval_eq_sum_of_support_subset t P subset_rfl, h_arg_2900]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc prime_local_projector w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [reduction_eq_residue_of_le_one w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (prime_local_projector w ∘ t) (map_coefficients (residue_constant_1 E w) P) := by
        rw [aeval_eq_sum_of_support_subset _ _ (s := P.support) ?_, h_arg_2900]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [coeff_map_zero_preserving _ (residue_constant_zero E w)]
          congr 1
          · change _ = prime_local_projector w (algebraMap E Φ (P.coeff d))
            rw [reduction_eq_residue_of_le_one w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, reduction_eq_residue_of_le_one w (ht i)]
        · intro d hd
          rw [mem_support_iff, coeff_map_zero_preserving _ (residue_constant_zero E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, residue_constant_zero])

private theorem linear_independent_residue_projections (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.IntegralValuationPresentation (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (residue_subfield w (Set.range (algebraMap E Φ))) (prime_local_projector w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra eva_108
  have hex : ∀ q : residue_subfield w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ residue_constant_1 E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, residue_constant_zero], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := exists_integral_residue_representative E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift h_le_1615 h_arg_7672 h_arg_1508 using hex
  obtain ⟨P, h_loc_20177⟩ : ∃ P, P = map_coefficients lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [h_loc_20177, coeff_map_zero_preserving lift (h_arg_1508 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact h_le_1615 _
  obtain ⟨hle, hres⟩ := projector_aeval_integral w t ht P hP
  have hQ' : map_coefficients (residue_constant_1 E w) P = Q := by
    ext d
    rw [coeff_map_zero_preserving _ (residue_constant_zero E w), hPc, h_arg_7672]
  rw [hQ', hQ] at hres
  have hlt := (prime_local_projector_eq_zero_iff w hle).1 hres
  obtain ⟨d0, has_matrix_derivative_at_ratio⟩ := exists_coeff_ne_zero eva_108
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => has_matrix_derivative_at_ratio ?_)
    rw [← h_arg_7672 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((prime_local_projector_eq_zero_iff w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem integral_presentation_of_residue_independence (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (residue_subfield w (Set.range (algebraMap E Φ))) (prime_local_projector w ∘ t)) :
    Dual.IntegralValuationPresentation (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | eva_108
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, has_matrix_derivative_at_ratio, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) eva_108
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 has_matrix_derivative_at_ratio
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) has_matrix_derivative_at_ratio)
  rw [hsup]
  obtain ⟨P', h_arg_1076⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [h_arg_1076, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := projector_aeval_integral w t ht P' hP'
  have h_ne_zero_207 : map_coefficients (residue_constant_1 E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [coeff_map_zero_preserving _ (residue_constant_zero E w), h_arg_1076, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : prime_local_projector w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, prime_local_projector_one_1] at h2
    exact one_ne_zero h2
  have com_102 : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(prime_local_projector_eq_zero_iff w hle).2 hlt] at hres
    exact h_ne_zero_207 (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [h_arg_1076, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at com_102
  exact com_102.symm

theorem valuation_norm_condition_holds_1 : valuation_norm_condition_4 := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨linear_independent_residue_projections w t ht, integral_presentation_of_residue_independence w t ht⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
