module
public import P.WeightedNormMulLe_M93639
public import P.ExistsRangeHom_M05425
public import P.NumberFieldValuationConditionValid_M24059
public import P.SpecializationComparison_M44924
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_condition_2
open MvPolynomial TensorProduct

variable (S : SmoothHomogeneousPresentation) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem aeval_smul_of_is_homogeneous {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem vanishing_of_common_zeros {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have h_ne_zero_35 : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 h_ne_zero_35, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have exists_det_difference_representation : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := exists_det_difference_representation hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem aeval_sum_elim_eq_sum {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem aeval_eq_zero_of_common_zeros {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let multiindex_coefficient : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range multiindex_coefficient)
  have h_loc_22616 : ∀ γ, multiindex_coefficient γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let auxiliary_coefficient_bound := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => auxiliary_coefficient_bound.repr ⟨multiindex_coefficient γ, h_loc_22616 γ⟩ u
  have hrep : ∀ γ, multiindex_coefficient γ = ∑ u, lam γ u • (auxiliary_coefficient_bound u : L) := fun γ => by
    have := congrArg Subtype.val (auxiliary_coefficient_bound.sum_repr ⟨multiindex_coefficient γ, h_loc_22616 γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine vanishing_of_common_zeros S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b analytic_polynomial_condition_of_special_linear hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have h_loc_24996 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [h_loc_24996]
        exact hF a b ha0 analytic_polynomial_condition_of_special_linear ha hb
      have := vanishing_of_common_zeros S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have h_loc_24996 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [h_loc_24996] at this
      exact this
    rw [aeval_sum_elim_eq_sum] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨multiindex_coefficient γ, h_loc_22616 γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, multiindex_coefficient]
    have := congrArg (fun w => auxiliary_coefficient_bound.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [aeval_sum_elim_eq_sum, ← Finset.sum_coe_sort F.support]
  have h_loc_5629 : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (auxiliary_coefficient_bound u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] multiindex_coefficient γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [h_loc_5629]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem product_map_aeval {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem tensor_mul_aeval {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem vanishing_of_presentation (hσ : Homogeneous_1 σ) (int_109 : projective_coordinate_polynomial_condition S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := vanishing_of_common_zeros S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := int_109 y hy0 hy
    rw [aeval_map_algebraMap]
    exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem geodesic_functional_estimate (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E L L
  obtain ⟨D', h1, h2⟩ := theta_embedding_of_point_specialization.tensor_product_independence i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def differential_polynomial_eval (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (exists_rational_shift_diagonal (pderiv (Sum.inl m) p)) * D (x m)

private theorem jacobian_minor_identity (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    coordinate_derivative lam o i x D =
      aeval x (exists_rational_shift_diagonal (lam o)) * differential_polynomial_eval S (lam i) x D - aeval x (exists_rational_shift_diagonal (lam i)) * differential_polynomial_eval S (lam o) x D := by
  simp only [coordinate_derivative, specialized_coordinate_polynomial, differential_polynomial_eval, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem derivative_product_evaluation (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (exists_rational_shift_diagonal p) * differential_polynomial_eval S q x D + aeval x (exists_rational_shift_diagonal q) * differential_polynomial_eval S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, differential_polynomial_eval,
    ← aeval_diagonal, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem base_change_projective_point (hσ : Homogeneous_1 σ) (int_109 : projective_coordinate_polynomial_condition S σ) (hL : polynomial_group_law_condition S σ law)
    {e : Fin (S.r + 1) → S.E} {h_loc_18639 : Fin (S.r + 1)} (he : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (he₀ : e h_loc_18639 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (exists_rational_shift_diagonal (law j l)) = algebraMap S.E L (e l) * aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) := by
  have := vanishing_of_common_zeros S (q := map (algebraMap S.k S.E) (exists_rational_shift_diagonal (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (exists_rational_shift_diagonal (law j h_loc_18639))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := int_109 y hy0 hy
    have h_loc_9292 : P.power_series_evaluation_condition σ := (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y h_loc_9292 h_loc_9292 hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, aeval_diagonal, aeval_diagonal,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz h_loc_18639, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, level_ne_one⟩ := hz
      have h0 := hs j l1 level_ne_one
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu h_loc_18639
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem homogeneous_relation_vanishes {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, analytic_norm_bound_eq⟩ := geodesic_functional_estimate S D
  have hT := aeval_eq_zero_of_common_zeros S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← product_map_aeval S i i', hT, map_zero]
  have h_loc_18421 := congrArg D' hK
  rw [IntegralExtensions_2.derivation_aeval_eq_sum, map_zero, Fintype.sum_sum_type] at h_loc_18421
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, analytic_norm_bound_eq, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at h_loc_18421
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have h_loc_16547 : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, product_map_aeval, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact h_loc_18421
  have h0 : tt = 0 := hi (h_loc_16547.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, tensor_mul_aeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem homogeneous_interpolation_of_empty_family (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : Homogeneous_1 σ) (int_109 : projective_coordinate_polynomial_condition S σ) (hL : polynomial_group_law_condition S σ law)
    {e : Fin (S.r + 1) → S.E} {h_loc_18639 : Fin (S.r + 1)} (he : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (he₀ : e h_loc_18639 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) ^ 2 * S.ω.value_1 a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a h_loc_18639 i)) * coordinate_derivative (law j) h_loc_18639 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) with h_arg_10410
  have homogeneous_pred : ∀ l, aeval x (exists_rational_shift_diagonal (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    base_change_projective_point S hσ int_109 hL he he₀ hx0 hx j l
  have hqv : ∀ l, coordinate_derivative (law j) h_loc_18639 l x D =
      g * (differential_polynomial_eval S (law j l) x D - algebraMap S.E L (e l) * differential_polynomial_eval S (law j h_loc_18639) x D) := fun l => by
    rw [jacobian_minor_identity, homogeneous_pred l, ← h_arg_10410]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, analytic_norm_bound_eq⟩ := geodesic_functional_estimate S D
  obtain ⟨Z, h_arg_9428⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, h_arg_13349⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', h_arg_12086⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, h_arg_4264⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [h_arg_4264, h_arg_9428, h_arg_13349, h_arg_12086]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [product_map_aeval S i i' x x, aeval_map_algebraMap]
  have h_lt_581 : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (vanishing_of_presentation S hσ int_109 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_arg_13349]
    exact this
  have h_loc_7364 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (vanishing_of_presentation S hσ int_109 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_arg_12086]
    exact this
  have hvo : v o = 1 := by simp [h_arg_13349, hxo]
  have h_loc_17893 : v' o = 1 := by simp [h_arg_12086, hxo]
  obtain ⟨WittCoordinateLift, h_loc_11712⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_lt_581 ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨NoetherianSetSystem, h_loc_18107⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_7364 ⟨o, hΛ o, by rw [h_loc_17893]; exact one_ne_zero⟩
  have h_ne_208 : z h_loc_18639 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z h_loc_18639 = 0 := hi ((congrFun h_arg_4264 h_loc_18639).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [h_arg_9428, map_zero] at this
    beta_reduce at this
    rw [tensor_mul_aeval, aeval_map_algebraMap] at this
    rw [h_arg_10410, aeval_diagonal]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 WittCoordinateLift NoetherianSetSystem v v' h_loc_11712 h_loc_18107
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub WittCoordinateLift NoetherianSetSystem).BaseChangeCompatibility w := S.G.sound K2 WittCoordinateLift NoetherianSetSystem v v' h_loc_11712 h_loc_18107 j' l' hjl
  have stable_subspace_of_commuting_span : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 exi_122 : Fin (S.r + 1) → S.E, a0 ≠ 0 → exi_122 ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval exi_122 (σ i) = 0) → aeval (Sum.elim a0 exi_122) N = 0 := by
      intro a0 exi_122 ha0 analytic_polynomial_condition_of_special_linear ha hb
      obtain ⟨P, hP⟩ := int_109 a0 ha0 ha
      obtain ⟨Q, hQ⟩ := int_109 exi_122 analytic_polynomial_condition_of_special_linear hb
      obtain ⟨-, hs⟩ := hL P Q a0 exi_122 ((HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hP).2 ha)
        ((HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases coordinate_height_bound_one : ∀ l, aeval (Sum.elim a0 exi_122) (law j l) = 0
      · rw [coordinate_height_bound_one a, coordinate_height_bound_one b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 exi_122) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at coordinate_height_bound_one hz2
      obtain ⟨l1, level_ne_one⟩ := coordinate_height_bound_one
      obtain ⟨exists_square_decomposition_of_quartic, exc_100⟩ := hz2
      obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image (hs j l1 level_ne_one) (S.G.sound S.E P Q a0 exi_122 hP hQ j' exists_square_decomposition_of_quartic exc_100)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := aeval_eq_zero_of_common_zeros S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [product_map_aeval, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← h_arg_13349, ← h_arg_12086] at hK
    exact sub_eq_zero.mp hK
  have hwo : w h_loc_18639 ≠ 0 := by
    intro h0
    apply hw.local_factor_congruence
    funext b
    have := stable_subspace_of_commuting_span h_loc_18639 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left h_ne_208
  let int_matrix_to_rat : Fin (S.r + 1) → K2 := fun l => z l / z h_loc_18639
  have h_loc_10958 : int_matrix_to_rat = (w h_loc_18639)⁻¹ • w := funext fun l => by
    simp only [int_matrix_to_rat, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff h_ne_208]
    have := stable_subspace_of_commuting_span h_loc_18639 l
    field_simp
    linear_combination -this
  have h_loc_9044 : ((S.G.group K2).sub WittCoordinateLift NoetherianSetSystem).BaseChangeCompatibility int_matrix_to_rat := by
    rw [h_loc_10958]
    exact hw.smul (inv_ne_zero hwo)
  have h_loc_15260 : S.ω.projective_chart_condition_1 h_loc_18639 int_matrix_to_rat := ⟨hΛ h_loc_18639, div_self h_ne_208, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous h_loc_9044⟩
  have h_loc_10226 : S.ω.projective_chart_condition_1 o v := ⟨hΛ o, hvo, h_lt_581⟩
  have h_loc_10970 : S.ω.projective_chart_condition_1 o v' := ⟨hΛ o, h_loc_17893, h_loc_7364⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have complex_function_pairing := (HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.gram_form_eq_quadratic_of_sum S.G S.homogeneous a D2).map_sub WittCoordinateLift NoetherianSetSystem
  rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a D2 h_loc_11712 h_loc_10226,
    HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a D2 h_loc_18107 h_loc_10970] at complex_function_pairing
  erw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a D2 h_loc_9044 h_loc_15260] at complex_function_pairing
  have h_loc_10998 : S.ω.value_1 a o v' D2 = 0 := by
    unfold HomogeneousCoefficientSystem.value_1
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [h_arg_12086, analytic_norm_bound_eq, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [h_arg_13349]
    exact this.symm
  have h_loc_20525 : S.ω.value_1 a o v D2 = i (S.ω.value_1 a o x D) := by
    unfold HomogeneousCoefficientSystem.value_1
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [h_arg_13349, hD1]
  rw [h_loc_10998, sub_zero, h_loc_20525] at complex_function_pairing
  set ζ := z h_loc_18639 with hζ
  have h_loc_16479 : int_matrix_to_rat = ζ⁻¹ • z := funext fun l => by
    simp only [int_matrix_to_rat, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have double_block_equiv_1 : ζ ^ (S.ω.M + 2) * i (S.ω.value_1 a o x D) =
      ∑ l, aeval z (S.ω.c a h_loc_18639 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← complex_function_pairing]
    unfold HomogeneousCoefficientSystem.value_1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval int_matrix_to_rat (S.ω.c a h_loc_18639 l) * D' (int_matrix_to_rat l)) = _
    have hA : aeval int_matrix_to_rat (S.ω.c a h_loc_18639 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a h_loc_18639 l) := by
      rw [h_loc_16479, aeval_smul_of_is_homogeneous (S.ω.homogeneous a h_loc_18639 l)]
    have hC : int_matrix_to_rat l * ζ = z l := div_mul_cancel₀ (z l) h_ne_208
    have hB : ζ * D' (int_matrix_to_rat l) = D' (z l) - int_matrix_to_rat l * D' ζ := by
      have h := D'.leibniz (int_matrix_to_rat l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_ne_208, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (int_matrix_to_rat l)) * hA + (aeval z (S.ω.c a h_loc_18639 l) * D' (int_matrix_to_rat l)) * hP +
      (aeval z (S.ω.c a h_loc_18639 l) * ζ) * hB - (aeval z (S.ω.c a h_loc_18639 l) * D' ζ) * hC
  rw [hζ] at double_block_equiv_1
  obtain ⟨differential_and_entire_of_lift, h_arg_12485⟩ : ∃ differential_and_entire_of_lift : Fin (S.r + 1) → L ⊗[S.E] L, differential_and_entire_of_lift = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have analytic_continuity_21 : ∀ l, Algebra.TensorProduct.productMap i i' (differential_and_entire_of_lift l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, IntegralExtensions_2.derivation_aeval_eq_sum, Fintype.sum_sum_type, h_arg_12485]
    simp only [Sum.elim_inl, Sum.elim_inr, h_arg_13349, h_arg_12086, hD1, analytic_norm_bound_eq, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, product_map_aeval,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have h_loc_5181 : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [h_arg_4264]
  have h_le_1259 : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_loc_18639 l))) =
      aeval z (S.ω.c a h_loc_18639 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, h_arg_4264]
  have com_102 : Algebra.TensorProduct.productMap i i' (S.ω.value_1 a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.value_1 a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨reindexed_coordinate_locus, h_loc_10696⟩ : ∃ reindexed_coordinate_locus : L ⊗[S.E] L, reindexed_coordinate_locus = Z h_loc_18639 ^ (S.ω.M + 2) * (S.ω.value_1 a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_loc_18639 l)) * (Z h_loc_18639 * differential_and_entire_of_lift l - Z l * differential_and_entire_of_lift h_loc_18639) := ⟨_, rfl⟩
  have adj_101 : reindexed_coordinate_locus = 0 := by
    apply hi
    rw [map_zero, h_loc_10696, map_sub, map_mul, map_pow, map_sum, com_102, h_loc_5181]
    simp only [map_mul, map_sub, h_le_1259, analytic_continuity_21, h_loc_5181]
    linear_combination double_block_equiv_1
  have h_loc_23508 : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [h_arg_9428]
    beta_reduce
    rw [tensor_mul_aeval, aeval_map_algebraMap, ← aeval_diagonal, homogeneous_pred l]
  have h_loc_8512 : ∀ l, Algebra.TensorProduct.lmul' S.E (differential_and_entire_of_lift l) = differential_polynomial_eval S (law j l) x D := fun l => by
    rw [h_arg_12485]
    beta_reduce
    rw [map_sum]
    unfold differential_polynomial_eval
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, tensor_mul_aeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      aeval_diagonal]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_loc_18639 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_loc_18639 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [h_loc_23508]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], aeval_smul_of_is_homogeneous (S.ω.homogeneous a h_loc_18639 l),
      aeval_algebraMap_apply L e]
  have coefficient_norm_4 : Algebra.TensorProduct.lmul' S.E reindexed_coordinate_locus = g ^ (S.ω.M + 2) * S.ω.value_1 a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_loc_18639 l))) *
        (g * differential_polynomial_eval S (law j l) x D - (algebraMap S.E L (e l) * g) * differential_polynomial_eval S (law j h_loc_18639) x D) := by
    rw [h_loc_10696, map_sub, map_mul, map_pow, map_sum, h_loc_23508, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, h_loc_23508, h_loc_23508, h_loc_8512, h_loc_8512, he₀, map_one, one_mul]
  have hfin := coefficient_norm_4.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) adj_101).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a h_loc_18639 l)) *
      (g * (differential_polynomial_eval S (law j l) x D - algebraMap S.E L (e l) * differential_polynomial_eval S (law j h_loc_18639) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_loc_18639 l))) *
        (g * differential_polynomial_eval S (law j l) x D - (algebraMap S.E L (e l) * g) * differential_polynomial_eval S (law j h_loc_18639) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem homogeneous_interpolation_at_point (hσ : Homogeneous_1 σ) (int_109 : projective_coordinate_polynomial_condition S σ) (hL : polynomial_group_law_condition S σ law)
    {e : Fin (S.r + 1) → S.E} {h_loc_18639 : Fin (S.r + 1)} (he : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (he₀ : e h_loc_18639 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (exists_rational_shift_diagonal (law j' h_loc_18639)) ^ 2 * coordinate_derivative (law j) h_loc_18639 i x D =
      aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) ^ 2 * coordinate_derivative (law j') h_loc_18639 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' h_loc_18639) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j h_loc_18639)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 analytic_polynomial_condition_of_special_linear ha hb
    obtain ⟨P, hP⟩ := int_109 a ha0 ha
    obtain ⟨Q, hQ⟩ := int_109 b analytic_polynomial_condition_of_special_linear hb
    obtain ⟨-, hs⟩ := hL P Q a b ((HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hP).2 ha) ((HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz h_loc_18639]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' h_loc_18639]
      ring
    push Not at hz hz'
    obtain ⟨l1, level_ne_one⟩ := hz
    obtain ⟨exists_square_decomposition_of_quartic, exc_100⟩ := hz'
    obtain ⟨u, -, hu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image (hs j l1 level_ne_one) (hs j' exists_square_decomposition_of_quartic exc_100)
    have h1 := congrFun hu i
    have h2 := congrFun hu h_loc_18639
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := homogeneous_relation_vanishes S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [derivative_product_evaluation, derivative_product_evaluation] at hd
  rw [jacobian_minor_identity, jacobian_minor_identity, base_change_projective_point S hσ int_109 hL he he₀ hx0 hx j i,
    base_change_projective_point S hσ int_109 hL he he₀ hx0 hx j' i]
  rw [base_change_projective_point S hσ int_109 hL he he₀ hx0 hx j i, base_change_projective_point S hσ int_109 hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) * aeval x (exists_rational_shift_diagonal (law j' h_loc_18639))) * hd

end Corollaries_1.LogCotangent_1.number_field_extension_condition_2
