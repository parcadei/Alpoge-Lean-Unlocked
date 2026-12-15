import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace SubfieldSpan

theorem aeval_scale_of_homogeneous {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem aeval_comp_alg_hom {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem aeval_zero_of_homogeneous_components {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def homogeneous_fraction_representation {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem homogeneous_fraction_of_mem_adjoin {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : homogeneous_fraction_representation (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_loc_2149, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [h_ne_zero_368, h_loc_2149]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h h_ne_zero_368
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_loc_2149, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [h_ne_zero_368, h_loc_2149]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem exists_common_denominator_of_log_height {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, h_ne_zero_368, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', h_loc_2149, hPQ'⟩ := homogeneous_fraction_of_mem_adjoin (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [h_ne_zero_368, h_loc_2149]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section ProperIntegralVariety

variable {k : Type} [Field k] (V : HomogeneousPrimeIdeal k)

theorem aeval_eq_quotient_map (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.exists_geometric_bound_of_generators p = algebraMap _ V.bombieri_lang_data (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.bombieri_lang_data :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.bombieri_lang_data).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.exists_geometric_bound_of_generators = f := MvPolynomial.algHom_ext fun i => by
    simp [f, HomogeneousPrimeIdeal.exists_geometric_bound_of_generators]
  rw [hf]
  rfl

theorem aeval_eq_zero_iff_mem_ideal_1 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.exists_geometric_bound_of_generators p = 0 ↔ p ∈ V.ideal := by
  rw [aeval_eq_quotient_map, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem constant_coeff_eq_zero_of_mem_ideal {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem insert_zero_generic_eq_zero_locus [Algebra k ℂ] :
    insert 0 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, HomogeneousPrimeIdeal.DifferentialGenericPoint]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, constant_coeff_eq_zero_of_mem_ideal V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem generic_point_analytic_condition [Algebra k ℂ] : bounded_height_set {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [insert_zero_generic_eq_zero_locus]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : Space_1 (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => aeval_zero_of_homogeneous_components _ _ fun m => ?_⟩
    have h_mem_2362 : c • y = fun i => c * y i := rfl
    rw [h_mem_2362, aeval_scale_of_homogeneous (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end ProperIntegralVariety


theorem normalized_prime_ideal_criterion {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : HomogeneousPrimeIdeal k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (Space_1 (N + 1)))
    (hS : coordinate_locus_condition (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA h_le_1636 : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (has_maximal_galois_displacement : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (h_le_5239 : aeval x has_maximal_galois_displacement ≠ 0)
    (h_loc_19459 : ∀ i, aeval x (A i) = t i * aeval x has_maximal_galois_displacement) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h_loc_13085 : ∀ l, (b l).IsHomogeneous (1 + h_le_1636)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (analytic_polynomial_condition_of_special_linear : aeval t (b 0) ≠ 0) (h_loc_13933 : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (h_loc_2815 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have h_loc_16679 : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have h_loc_11039 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x has_maximal_galois_displacement ^ m * aeval t p := fun p m hp => by
    rw [aeval_comp_alg_hom]
    have : (fun i => aeval x (A i)) = fun i => aeval x has_maximal_galois_displacement * t i :=
      funext fun i => by rw [h_loc_19459]; exact mul_comm _ _
    rw [this, aeval_scale_of_homogeneous hp]
  have h_loc_10843 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x has_maximal_galois_displacement ^ m * aeval t p := fun p m hp => by
    rw [aeval_comp_alg_hom]
    have : (fun i => aeval x (a i)) = fun i => aeval x has_maximal_galois_displacement * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, h_loc_19459]
      exact mul_comm _ _
    rw [this, aeval_scale_of_homogeneous hp]
  have h_mem_816 : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + h_le_1636, 1 + dA, a, b, X 0 ^ h_le_1636 * aeval A (b 0), by omega, h_loc_13085, h_loc_16679, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, h_loc_11039 _ _ (h_loc_13085 0),
      h_loc_10843 G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_5239) analytic_polynomial_condition_of_special_linear) (mul_ne_zero (pow_ne_zero _ h_le_5239) h_loc_2815)
  · intro y hy
    have wed_100 : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases height_cons_one_le_sum : (fun i => aeval y (a i)) = 0
      · exact Or.inl height_cons_one_le_sum
      · refine Or.inr ⟨height_cons_one_le_sum, fun p hp => aeval_zero_of_homogeneous_components _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← aeval_comp_alg_hom y a]
        refine h_mem_816 y hy _ _ (hq.aeval a h_loc_16679) ?_
        rw [h_loc_10843 _ _ hq, h_loc_13933 _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + h_le_1636)) :=
        ((isHomogeneous_X _ _).mul ((h_loc_13085 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((h_loc_13085 0).aeval A hA))
      have h0 := h_mem_816 y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_loc_11039 _ _ (h_loc_13085 l), h_loc_11039 _ _ (h_loc_13085 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [wed_100, aeval_scale_of_homogeneous (h_loc_13085 l), ← aeval_comp_alg_hom y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ h_le_1636 * h0

theorem exists_generic_projective_point {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.coordinate_field_of_two_families), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.coordinate_field_of_two_families, (z : V.bombieri_lang_data) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.bombieri_lang_data)) := by
  obtain ⟨i0, mul_vec_mem_kernel⟩ := V.relevant
  have h_loc_1941 : ∀ j, X j ∉ V.ideal → V.exists_geometric_bound_of_generators j ≠ 0 := fun j hj h0 =>
    hj ((aeval_eq_zero_iff_mem_ideal_1 V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := h_loc_1941 i0 mul_vec_mem_kernel
  have h_loc_9722 : ∀ i, V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators i0 ∈ V.coordinate_field_of_two_families := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, mul_vec_mem_kernel, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.coordinate_field_of_two_families,
      ∀ i, (t i : V.bombieri_lang_data) = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators i0 :=
    ⟨fun i => ⟨_, h_loc_9722 i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.bombieri_lang_data)) = fun i => (V.exists_geometric_bound_of_generators i0)⁻¹ * V.exists_geometric_bound_of_generators i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.coordinate_field_of_two_families) : V.bombieri_lang_data) =
        (V.exists_geometric_bound_of_generators i0)⁻¹ ^ m * aeval V.exists_geometric_bound_of_generators p := by
      exact (comp_aeval_apply t V.coordinate_field_of_two_families.val p).trans
        ((congrArg (aeval · p) htc).trans (aeval_scale_of_homogeneous hp _ _))
    rw [← aeval_eq_zero_iff_mem_ideal_1, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.coordinate_field_of_two_families ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := h_loc_1941 j hj
    have : V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j = (t i : V.bombieri_lang_data) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem normalized_point_specialization {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (mem_base_of_mem_dvr_localizations : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (h_le_1636 : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + h_le_1636)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨h_le_1636, B, weighted_value_condition, hB, _, h_loc_20573, h_loc_22689⟩ := exists_common_denominator_of_log_height (k := k)
    (fun i => φ (t i)) i0 (by rw [mem_base_of_mem_dvr_localizations, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t weighted_value_condition := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact h_loc_22689 l)
  have h_ne_zero_338 : aeval t weighted_value_condition ≠ 0 := fun h0 => h_loc_20573 (by rw [hφ, h0, map_zero])
  refine ⟨h_le_1636, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, mem_base_of_mem_dvr_localizations, one_mul, hBt, hx0]
  · simpa [mem_base_of_mem_dvr_localizations, hBt, hx0] using h_ne_zero_338

theorem exists_common_homogeneous_denominator {k : Type} [Field k] [Algebra k ℂ] (V : HomogeneousPrimeIdeal k)
    (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families)
    (S : Set (Space_1 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : coordinate_locus_condition (k := k) Y.x S) (hG : G.IsHomogeneous g) (h_mem_389 : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, mem_base_of_mem_dvr_localizations, exc_101, hgen⟩ := exists_generic_projective_point V
  obtain ⟨dA, A, has_maximal_galois_displacement, hA, _, h_le_5239, h_loc_19459⟩ := exists_common_denominator_of_log_height (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.integral_comparison_eq]; exact IntermediateField.mem_top)
  obtain ⟨h_le_1636, b, h_loc_13085, hbt, analytic_polynomial_condition_of_special_linear⟩ := normalized_point_specialization V.coordinate_field_of_two_families.val t i0 mem_base_of_mem_dvr_localizations Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact normalized_prime_ideal_criterion V Y.x Y.x_zero S hS G g hG t dA h_le_1636 A has_maximal_galois_displacement hA h_le_5239 h_loc_19459 b h_loc_13085 hbt analytic_polynomial_condition_of_special_linear
    (fun p hp m hm => (exc_101 p m hm).2 hp) (fun h0 => h_mem_389 ((exc_101 G g hG).1 h0))

end SubfieldSpan

theorem is_birational : Birational_1 := by
  intro k _ _ V Y S G g hS hG h_mem_389
  exact ⟨SubfieldSpan.generic_point_analytic_condition V, SubfieldSpan.exists_common_homogeneous_denominator V Y S G g hS hG h_mem_389⟩

end w_arith.Hyperbolic_1

