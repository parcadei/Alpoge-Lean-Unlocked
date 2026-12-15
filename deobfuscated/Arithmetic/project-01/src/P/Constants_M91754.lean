import P.LocalizationAwayOfKernel_M11002
import P.Core_M06462

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : Equ_100} {A : Abe_100 K} {ι : Type} {c : AffineRatioCover A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def selected_monomial_transform (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

theorem selected_monomial_transform_is_homogeneous (k : ι) {n : ℕ} {p : MvPolynomial ι S} (h : p.totalDegree < n) :
    (selected_monomial_transform k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

theorem eval_selected_transform (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ) (p : MvPolynomial ι S) :
    eval₂ e x (selected_monomial_transform k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [selected_monomial_transform, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

theorem eval_selected_transform_zero (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (selected_monomial_transform k n p) = 0 := by
  rw [selected_monomial_transform, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

theorem eval_homogeneous_mul_1 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

theorem ev_eq_embedding_evaluation {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear h s :=
  is_dependent_over_set.SchemeGeometry_5.eval_eq_quadratic_remainder h s

noncomputable def constants_1 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

theorem from_spec_comp_eq_spec_map (hU : IsAffineOpen U) : hU.fromSpec ≫ g = specMap_1 (constants_1 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem eval_constants {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R} (he : P ≫ g = specMap_1 e) (a : S) :
    ev P U (constants_1 g U a) = e a :=
  (is_dependent_over_set.WeightedHomogeneousEvaluation.eval_pull hP g (U := ⊤) le_top _).trans (he ▸ is_dependent_over_set.WeightedHomogeneousEvaluation.eval_spec_map_1 e a)

theorem is_unit_germ_of_not_mem {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (constants_1 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

theorem reduced_affine_pullback_of_radical (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (specMap_1 σ) (specMap_1 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

theorem reduced_pullback_of_locally_radical (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (constants_1 g U)).IsRadical) :
    IsReduced (pullback g (specMap_1 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [from_spec_comp_eq_spec_map]
  exact reduced_affine_pullback_of_radical _ I (h y)

end

theorem ProperFlatModel.weighted_homogeneous_aeval (h : ProperFlatModel c G j) {F : Type} [Field F] {i : K →+* F} (P : WittCoordinateLift A i) :
    (P.derivation_compatibility_of_realizations ≫ j) ≫ G.hom = specMap_1 (i.comp O.subtype) := by
  rw [Category.assoc, h.tangent_finrank_eq_trdeg_of_adjoin_eq_top.w, ← Category.assoc, show P.derivation_compatibility_of_realizations ≫ A.X.hom = specMap_1 i from Over.w P.hom,
    ← Spec.map_comp]
  rfl

theorem ProperFlatModel.evaluation_compatible_of_normalized (h : ProperFlatModel c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F) (P : WittCoordinateLift A i) x,
      c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x → x k = 1 → ∀ p, ev (P.derivation_compatibility_of_realizations ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n) (hq : q.totalDegree < n * m)
    (e : φ p ^ m = constants_1 G.hom U π * φ q) (P : TranslatedThresholdFamily A) (y : ι → Alg_100) (hy : c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) :
    aeval y (map O.subtype (selected_monomial_transform k n p ^ m - C π * selected_monomial_transform k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_selected_transform_zero _ hk hp, eval_selected_transform_zero _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.represents_in_ratio_cover P.derivation_compatibility_of_realizations fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.derivation_compatibility_of_realizations ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [ev, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hP) e
  rw [map_pow, map_mul, ← ev_eq_embedding_evaluation, ← ev_eq_embedding_evaluation, ← ev_eq_embedding_evaluation, h₁, h₁,
    eval_constants _ hP (h.weighted_homogeneous_aeval P)] at h₂
  have h₃ := eval_homogeneous_mul_1 ((algebraMap K Alg_100).comp O.subtype)
    (((selected_monomial_transform_is_homogeneous k hp).pow m).sub ((selected_monomial_transform_is_homogeneous k hq).C_mul π)) (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_selected_transform _ (by exact inv_mul_cancel₀ hk),
    eval_selected_transform _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem ProperFlatModel.reduced_residue_pullback [IsDiscreteValuationRing O] (h : ProperFlatModel c G j) {π : O.toSubring}
    (hπ : Irreducible π) (law : integral_cover_condition c O.toSubring π) :
    IsReduced (pullback G.hom (specMap_1 (IsLocalRing.residue O))) := by
  refine reduced_pullback_of_locally_radical G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, exi_115⟩ := h.exists_curve_derivation_bound y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (is_unit_germ_of_not_mem G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.tangent_finrank_eq_trdeg_of_adjoin_eq_top.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := exists_countable_field_of_not_mem_range h.tangent_finrank_eq_trdeg_of_adjoin_eq_top hj
  let P : WittCoordinateLift A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.derivation_compatibility_of_realizations ≫ j = specMap_1 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ : ⊤ ≤ (P.derivation_compatibility_of_realizations ≫ j) ⁻¹ᵁ U ∧ ∀ s, ev (P.derivation_compatibility_of_realizations ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x := by
    have h₄ : ev P.derivation_compatibility_of_realizations (c.domain k) (c.ratio k k) = 1 := by rw [c.tangent_minor_self_eq_one, ev_eq_embedding_evaluation h₃, map_one]
    exact ⟨fun i => ev P.derivation_compatibility_of_realizations (c.domain k) (c.ratio k i), h₄, k, h₃, by simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := exi_115 F _ P _ hx h₄
  have hg : projective_polynomial_condition R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (selected_monomial_transform_is_homogeneous k hp) (selected_monomial_transform_is_homogeneous k hq)
    (h.evaluation_compatible_of_normalized exi_115 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (eval_constants G.hom h₁ (h.weighted_homogeneous_aeval P) π)
  have h₈ := (eval_selected_transform _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (constants_1 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end NumberFieldEmbeddings_1
