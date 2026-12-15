module
public import P.AdjoinEqTopOfConsecutiveOrders_M84330

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
open MvPolynomial HomogeneousCoefficientSystem
variable (S : SmoothHomogeneousPresentation)

private theorem homogeneous_eval_of_compatible_points {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.FieldValuedPoint M}
    {x y : Fin (S.r + 1) → M} (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem homogeneous_base_change_compatibility {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.FieldValuedPoint S.E)} {δ : S.G.FieldValuedPoint M} (hδ : S.point_specialization_condition H δ) {x : Fin (S.r + 1) → M} (hx : δ.BaseChangeCompatibility x)
    {Ψ : MvPolynomial (Fin (S.r + 1)) M} {d : ℕ} (hΨ : Ψ.IsHomogeneous d)
    (hH : ∀ h ∈ H, aeval (fun l => algebraMap S.E M (h.1.rep l)) Ψ = 0) : aeval x Ψ = 0 := by
  classical
  let b := Module.Free.chooseBasis S.E M
  let part : Module.Free.ChooseBasisIndex S.E M → MvPolynomial (Fin (S.r + 1)) S.E := fun β =>
    ∑ m ∈ Ψ.support, monomial m (b.repr (Ψ.coeff m) β)
  have hcoeff : ∀ β m, (part β).coeff m = b.repr (Ψ.coeff m) β := by
    intro β m
    simp only [part, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      simp
  let T := Ψ.support.biUnion fun m => (b.repr (Ψ.coeff m)).support
  have hsplit : Ψ = ∑ β ∈ T, C (b β) * map (algebraMap S.E M) (part β) := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
    by_cases hm : m ∈ Ψ.support
    · conv_lhs => rw [← b.linearCombination_repr (Ψ.coeff m), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset (b.repr (Ψ.coeff m))
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (Ψ.coeff m)).support) hm) (fun β a => a • b β)
        fun β _ => zero_smul S.E (b β)]
      exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.1 hm]
  have exi_115 : ∀ z : Fin (S.r + 1) → M, aeval z Ψ = ∑ β ∈ T, b β * aeval z (part β) := by
    intro z
    conv_lhs => rw [hsplit]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  have shear_error_le_max : ∀ β, (part β).IsHomogeneous d := by
    intro β m hm
    apply hΨ
    intro h0
    apply hm
    rw [hcoeff, h0]
    simp
  have h_mem_816 : ∀ β ∈ T, ∀ h ∈ H, aeval h.1.rep (part β) = 0 := by
    intro β hβ h hh
    have h0 := hH h hh
    rw [exi_115] at h0
    have li := (linearIndependent_iff'.1 b.linearIndependent) T (fun β => aeval h.1.rep (part β)) ?_ β hβ
    · exact li
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e := intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId S.E M) h.1.rep (part β)
    simp only [Algebra.ofId_apply] at e
    rw [e, Algebra.smul_def, mul_comm]
  rw [exi_115]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [(homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep δ) hx (shear_error_le_max β)).1 (hδ _ d (shear_error_le_max β) (h_mem_816 β hβ)), mul_zero]

private theorem aeval_eq_zero_of_point_specialization {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.FieldValuedPoint S.E)} {δ : S.G.FieldValuedPoint M} (hδ : S.point_specialization_condition H δ) {x : Fin (S.r + 1) → M} (hx : δ.BaseChangeCompatibility x)
    (Ψ : MvPolynomial (Fin (S.r + 1)) M)
    (hH : ∀ h ∈ H, ∀ t : S.E, t ≠ 0 → aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ = 0) :
    aeval x Ψ = 0 := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  rw [← sum_homogeneousComponent Ψ, map_sum]
  refine Finset.sum_eq_zero fun d hd =>
    homogeneous_base_change_compatibility S hδ hx (homogeneousComponent_isHomogeneous d Ψ) fun h hh => ?_
  set y : Fin (S.r + 1) → M := fun l => algebraMap S.E M (h.1.rep l) with hy
  set F : Polynomial M := ∑ d ∈ Finset.range (Ψ.totalDegree + 1),
    Polynomial.C (aeval y (homogeneousComponent d Ψ)) * Polynomial.X ^ d with h_loc_13165
  have hF : ∀ t : S.E, F.eval (algebraMap S.E M t) = aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ := by
    intro t
    have e : (fun l => algebraMap S.E M (t * h.1.rep l)) = algebraMap S.E M t • y := by
      funext l
      simp [hy, smul_eq_mul]
    rw [e]
    simp only [h_loc_13165, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent Ψ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous d Ψ)]
    ring
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((algebraMap S.E M) '' ({0}ᶜ : Set S.E)).Infinite :=
      Set.Infinite.image (algebraMap S.E M).injective.injOn (Set.finite_singleton 0).infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact hH h hh t ht
  have := congrArg (fun q : Polynomial M => q.coeff d) hF0
  simp only [h_loc_13165, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at this
  simpa [Finset.mem_range.1 hd] using this

private theorem aeval_sum_variables {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (z : Fin (S.r + 1) → N) (g : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) N) (j : Fin S.G.n)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval z (aeval (fun l => aeval g (S.G.law j l)) q) =
      aeval (fun l => aeval (fun s => aeval z (g s)) (S.G.law j l)) q := by
  have e1 := intermediate_field_condition_108.aeval_alg_hom_apply ((aeval z).restrictScalars S.E) (fun l => aeval g (S.G.law j l)) q
  simp only [AlgHom.restrictScalars_apply] at e1
  rw [← e1]
  refine congrArg (fun v => aeval v q) (funext fun l => ?_)
  have e2 := intermediate_field_condition_108.aeval_alg_hom_apply ((aeval z).restrictScalars S.k) g (S.G.law j l)
  simp only [AlgHom.restrictScalars_apply] at e2
  exact e2.symm

private theorem constant_point_scaled_compatibility {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (c : S.G.FieldValuedPoint S.E) {t : S.E} (ht : t ≠ 0) : (S.const N c).BaseChangeCompatibility fun l => algebraMap S.E N (t * c.1.rep l) := by
  have h1 : (S.const N c).BaseChangeCompatibility fun l => algebraMap S.E N (c.1.rep l) := by
    have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E N) (FieldValuedPoint.base_change_compatible_rep c)
    simpa [SmoothHomogeneousPresentation.const] using this
  convert h1.smul ((map_ne_zero (algebraMap S.E N)).2 ht) using 1
  funext l
  simp [smul_eq_mul]

private theorem constant_point_specialization {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : Set (S.G.FieldValuedPoint S.E)} {c : S.G.FieldValuedPoint S.E} (hc : c ∈ H) : S.point_specialization_condition H (S.const N c) := by
  intro q e hq h_mem_816
  rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) (constant_point_scaled_compatibility S c one_ne_zero) hq]
  have := intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId S.E N) c.1.rep q
  simp only [Algebra.ofId_apply] at this
  simp only [one_mul]
  rw [this, h_mem_816 c hc, map_zero]

private theorem field_point_map_preserves_membership {K N : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N] (f : K →ₐ[S.E] N) {H : Set (S.G.FieldValuedPoint S.E)} {δ : S.G.FieldValuedPoint K} (hδ : S.point_specialization_condition H δ) :
    S.point_specialization_condition H (S.G.map S.homogeneous (f.restrictScalars S.k) δ) := by
  intro q e hq h_mem_816
  have hy := S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) (FieldValuedPoint.base_change_compatible_rep δ)
  rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hy hq]
  show aeval (fun l => f (δ.1.rep l)) q = 0
  rw [intermediate_field_condition_108.aeval_alg_hom_apply f, hδ q e hq h_mem_816, map_zero]

private theorem homogeneous_vanishing_on_points {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : AddSubgroup (S.G.FieldValuedPoint S.E)} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h_mem_816 : ∀ p ∈ (H : Set (S.G.FieldValuedPoint S.E)), aeval p.1.rep q = 0) {A B : S.G.FieldValuedPoint N}
    {a b : Fin (S.r + 1) → N} (ha : A.BaseChangeCompatibility a) (hb : B.BaseChangeCompatibility b) (hAB : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (A - B))
    (j : Fin S.G.n) : aeval (fun l => aeval (Sum.elim a b) (S.G.law j l)) q = 0 := by
  by_cases h0 : (fun l => aeval (Sum.elim a b) (S.G.law j l)) = 0
  · rw [h0]
    have e0 := intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId S.E N) (0 : S.G.FieldValuedPoint S.E).1.rep q
    rw [h_mem_816 0 H.zero_mem, map_zero] at e0
    have h1 := intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq (0 : N)
      (fun l => Algebra.ofId S.E N ((0 : S.G.FieldValuedPoint S.E).1.rep l))
    rw [zero_smul, e0, mul_zero] at h1
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs := S.G.sound N A B a b ha hb j l hl
    exact (homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hs hq).1 (hAB q e hq h_mem_816)

private theorem subgroup_point_specialization {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (H : AddSubgroup (S.G.FieldValuedPoint S.E)) {δ δ' : S.G.FieldValuedPoint M} (hδ : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) δ)
    (prime_measure_eq_3 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) δ') : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (δ - δ') := by
  intro q e hq h_mem_816
  have hX : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim X (fun m => C (w m)) s)) = Sum.elim z w := by
    intro w z
    funext s
    cases s <;> simp
  have hY : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim (fun m => C (w m)) X s)) = Sum.elim w z := by
    intro w z
    funext s
    cases s <;> simp
  have h_mem_393 : ∀ {x : Fin (S.r + 1) → M}, δ.BaseChangeCompatibility x → ∀ h' ∈ H, ∀ t : S.E, t ≠ 0 → ∀ j,
      aeval (fun l => aeval (Sum.elim x fun m => algebraMap S.E M (t * h'.1.rep m)) (S.G.law j l)) q = 0 := by
    intro x hx h' hh' t ht j
    have hΨ := fun z => aeval_sum_variables S z
      (Sum.elim X fun m => C (algebraMap S.E M (t * h'.1.rep m))) j q
    simp only [hX] at hΨ
    rw [← hΨ]
    refine aeval_eq_zero_of_point_specialization S hδ hx _ fun h hh s hs => ?_
    rw [hΨ]
    refine homogeneous_vanishing_on_points S hq h_mem_816 (constant_point_scaled_compatibility S h hs) (constant_point_scaled_compatibility S h' ht) ?_ j
    rw [← map_sub]
    exact constant_point_specialization S (H.sub_mem hh hh')
  have h_le_4772 : ∀ {x x' : Fin (S.r + 1) → M}, δ.BaseChangeCompatibility x → δ'.BaseChangeCompatibility x' → ∀ j,
      aeval (fun l => aeval (Sum.elim x x') (S.G.law j l)) q = 0 := by
    intro x x' hx hx' j
    have hΨ := fun z => aeval_sum_variables S z (Sum.elim (fun m => C (x m)) X) j q
    simp only [hY] at hΨ
    rw [← hΨ]
    refine aeval_eq_zero_of_point_specialization S prime_measure_eq_3 hx' _ fun h hh s hs => ?_
    rw [hΨ]
    exact h_mem_393 hx h hh s hs j
  obtain ⟨j, l, hjl⟩ := S.G.complete M δ δ' _ _ (FieldValuedPoint.base_change_compatible_rep δ) (FieldValuedPoint.base_change_compatible_rep δ')
  have hs := S.G.sound M δ δ' _ _ (FieldValuedPoint.base_change_compatible_rep δ) (FieldValuedPoint.base_change_compatible_rep δ') j l hjl
  exact (homogeneous_eval_of_compatible_points S hs (FieldValuedPoint.base_change_compatible_rep _) hq).1 (h_le_4772 (FieldValuedPoint.base_change_compatible_rep δ) (FieldValuedPoint.base_change_compatible_rep δ') j)

theorem point_subgroup_base_change (H : AddSubgroup (S.G.FieldValuedPoint S.E)) {K K' K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K'] [Field K₂]
    [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂] (i : K →ₐ[S.E] K₂) (i' : K' →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : S.G.FieldValuedPoint K} {P' : S.G.FieldValuedPoint K'}
    (hP : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) P) (hP' : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) P') :
    S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E))
      (S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P') :=
  subgroup_point_specialization S H (field_point_map_preserves_membership S i hP) (field_point_map_preserves_membership S i' hP')

theorem point_specialization_translate_1 (H : AddSubgroup (S.G.FieldValuedPoint S.E)) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.FieldValuedPoint K} (hP : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) P) {c : S.G.FieldValuedPoint S.E}
    (hc : c ∈ H) : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (P + S.const K c) := by
  have := subgroup_point_specialization S H hP (constant_point_specialization S (N := K) (H.neg_mem hc))
  rwa [map_neg, sub_neg_eq_add] at this

end Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
