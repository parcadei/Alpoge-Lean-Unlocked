import P.SectionValueEqPullback_M39667
import P.ProperFlatModel_M82967
import P.VariableMemNegWeight_M77996

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : faltings_data} {A : AbelianVariety_2 K} {ι : Type} {c : AffineRatioCover A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def selected_monomial_transform (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem selected_monomial_transform_is_homogeneous (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (selected_monomial_transform k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem eval_selected_transform (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (selected_monomial_transform k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [selected_monomial_transform, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem eval_selected_transform_zero (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (selected_monomial_transform k n p) = 0 := by
  rw [selected_monomial_transform, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem eval_homogeneous_mul_1 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem eval_section_eq_of_preimage_top {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    eval_section_at_point P U s = sections_to_point h s :=
  section_value_eq_affine_eval h s

noncomputable def constants_1 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem from_spec_comp_eq_spec_map (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = spec_map (constants_1 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem eval_constant_section {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = spec_map e) (a : S) :
    eval_section_at_point P U (constants_1 g U a) = e a :=
  (section_value_app_le_1 hP g (U := ⊤) le_top _).trans (he ▸ section_value_spec_map e a)

private theorem is_unit_germ_of_not_mem {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (constants_1 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem reduced_affine_pullback_of_radical (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (spec_map σ) (spec_map (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem reduced_pullback_of_locally_radical (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (constants_1 g U)).IsRadical) :
    IsReduced (pullback g (spec_map (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [from_spec_comp_eq_spec_map]
  exact reduced_affine_pullback_of_radical _ I (h y)

end

theorem ProperFlatModel.weighted_homogeneous_aeval (h : ProperFlatModel c G j) {F : Type} [Field F] {i : K →+* F}
    (P : integral_realization_type A i) :
    (P.point_morphism ≫ j) ≫ G.hom = spec_map (i.comp O.subtype) := by
  rw [Category.assoc, h.tangent_finrank_eq_trdeg_of_adjoin_eq_top.w, ← Category.assoc,
    show P.point_morphism ≫ A.X.hom = spec_map i from Over.w P.point_morphism_1,
    ← Spec.map_comp]
  rfl

theorem ProperFlatModel.evaluation_compatible_of_normalized (h : ProperFlatModel c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : integral_realization_type A i) x,
      c.represents_in_ratio_cover P.point_morphism x → x k = 1 → ∀ p,
        eval_section_at_point (P.point_morphism ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = constants_1 G.hom U π * φ q) (P : faltings_model_data A) (y : ι →
      base_field) (hy : c.represents_in_ratio_cover P.point_morphism y) :
    aeval y (map O.subtype (selected_monomial_transform k n p ^ m - C π * selected_monomial_transform k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_selected_transform_zero _ hk hp,
      eval_selected_transform_zero _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.represents_in_ratio_cover P.point_morphism fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.point_morphism ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [eval_section_at_point, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (sections_to_point hP) e
  rw [map_pow, map_mul, ← eval_section_eq_of_preimage_top, ← eval_section_eq_of_preimage_top, ← eval_section_eq_of_preimage_top, h₁, h₁,
    eval_constant_section _ hP (h.weighted_homogeneous_aeval P)] at h₂
  have h₃ := eval_homogeneous_mul_1 ((algebraMap K base_field).comp O.subtype)
    (((selected_monomial_transform_is_homogeneous k hp).pow m).sub ((selected_monomial_transform_is_homogeneous k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_selected_transform _ (by
    exact inv_mul_cancel₀ hk),
    eval_selected_transform _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem ProperFlatModel.reduced_residue_pullback [IsDiscreteValuationRing O] (h : ProperFlatModel c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : integral_cover_condition c O.toSubring π) :
    IsReduced (pullback G.hom (spec_map (IsLocalRing.residue O))) := by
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
  let P : integral_realization_type A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.point_morphism ≫ j = spec_map (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.point_morphism ≫ j) ⁻¹ᵁ U ∧ ∀ s, eval_section_at_point (P.point_morphism ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ value_from_affine_spec hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.point_morphism ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.represents_in_ratio_cover P.point_morphism x := by
    have h₄ : eval_section_at_point P.point_morphism (c.domain k) (c.ratio k k) = 1 := by
      rw [c.tangent_minor_self_eq_one, eval_section_eq_of_preimage_top h₃, map_one]
    exact ⟨fun i => eval_section_at_point P.point_morphism (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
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
  have hr := (law F R hR).reduced _ _ _ m (selected_monomial_transform_is_homogeneous k hp)
    (selected_monomial_transform_is_homogeneous k hq)
    (h.evaluation_compatible_of_normalized exi_115 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (eval_constant_section G.hom h₁ (h.weighted_homogeneous_aeval P) π)
  have h₈ := (eval_selected_transform _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (constants_1 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem glue_morphisms_of_affine_point_agreement {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem scheme_descent_along_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section AffineRatioCover
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : AffineRatioCover Y ι)
  (O : ValuationSubring K)

noncomputable def AffineRatioCover.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem AffineRatioCover.spec_map_const (k : ι) :
    spec_map (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def AffineRatioCover.value_1 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem spec_map_comp_2 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    spec_map (a.comp b) = spec_map a ≫ spec_map b := by
  rw [spec_map, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem spec_map_injective {S : Type} [CommRing S] {a b : R →+* S}
    (h : spec_map a = spec_map b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem AffineRatioCover.constant_coeff_eq_algebra_map {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (spec_map a ≫ (c.affine k).fromSpec) ≫ Y.hom = spec_map e) :
      a.comp (c.const k) = e :=
  spec_map_injective (by rw [spec_map_comp_2, c.spec_map_const, ← h, Category.assoc])

private theorem AffineRatioCover.exists_rescaled_parameter_bounds {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : spec_map a ≫ (c.affine k).fromSpec = spec_map b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, complex_linear_part_basis⟩ := value_from_affine_spec (c.affine k) a
  obtain ⟨hl, antilinear_part_eq⟩ := value_from_affine_spec (c.affine l) b
  refine ⟨?_, c.constant_coeff_eq_algebra_map ?_, fun i => ?_⟩
  · rw [← complex_linear_part_basis, ← preimage_basic_open_top_iff_value_is_unit hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_map_comp_2, c.spec_map_const, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← complex_linear_part_basis, ← complex_linear_part_basis, ← antilinear_part_eq]
    exact this.trans (congrArg (fun P => _ * eval_section_at_point P _ _) H)

private theorem AffineRatioCover.map_bivariate_value {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.value_1 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem AffineRatioCover.exists_pow_mul_mem_subring {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.value_1 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.value_1 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, antilinear_part_eq⟩ := value_from_affine_spec (c.affine l) b
  have hk : ⊤ ≤ (spec_map b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (preimage_basic_open_top_iff_value_is_unit hl (c.ratio l k)).2
      ((antilinear_part_eq _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.exists_rescaled_parameter_bounds (spec_point_value_comp_from_spec (c.affine k) hk).symm
  have : b (c.value_1 O l p) = 0 := by
    rw [c.map_bivariate_value, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      eval_two_smul_of_is_homogeneous hp, ← c.map_bivariate_value, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def AffineRatioCover.valuation_approximation_of_dedekind : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.value_1 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem AffineRatioCover.homogeneous_component_mem_ideal :
    ∀ p ∈ c.valuation_approximation_of_dedekind O, ∀ n, homogeneousComponent n p ∈ c.valuation_approximation_of_dedekind O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem AffineRatioCover.section_eq_zero_of_values_zero (k : ι) : ∀ p ∈ c.valuation_approximation_of_dedekind O, c.value_1 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.value_1 O k))).2 (fun _ hx => hx.2 k) hp

private theorem AffineRatioCover.exists_clear_chart_denominator (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.value_1 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := value_from_affine_spec (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (spec_map (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [spec_map, ← c.spec_map_const])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, AffineRatioCover.value_1, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [AffineRatioCover.value_1, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, AffineRatioCover.value_1, eval₂Hom_X']
    ring

variable {c O} (M : PolynomialSchemeCharts (c.valuation_approximation_of_dedekind O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.exists_nonzero_integer_specialization k) = c.value_1 O k)
include hα

private theorem map_specialization_eq_eval (k : ι) (p : MvPolynomial ι O) : α k (M.exists_nonzero_integer_specialization k p) = c.value_1 O k p :=
  RingHom.congr_fun (hα k) p

private theorem specialize_variable_eq_ratio (k i : ι) : α k (M.exists_nonzero_integer_specialization k (X i)) = c.ratio k i :=
  (map_specialization_eq_eval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem chart_hom_on_constants (k : ι) (o : O) : α k (M.exists_nonzero_integer_specialization k (C o)) = c.const k o :=
  (map_specialization_eq_eval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem coordinate_injective_1 [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.exists_theta_mem_mul_with_smul_identity k s
  choose N hN using c.exists_pow_mul_mem_subring O hp ((map_specialization_eq_eval M hα k p).symm.trans hs)
  have := M.frobenius_lift_approximation k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.value_1 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.eval_variable_eq_one, one_pow, one_mul] at this

private theorem flat_chart_composite [Fintype ι] (k : ι) : Flat (M.exists_chart_for_parameter_fiber k ≫ M.space.hom) := by
  rw [M.chart_comp_structure, Flat.SpecMap_iff]
  let := ((M.exists_nonzero_integer_specialization k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← chart_hom_on_constants M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact coordinate_injective_1 M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem chart_is_pullback [Fintype ι] (k : ι) :
    IsPullback (spec_map (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.exists_chart_for_parameter_fiber k ≫ M.space.hom) (spec_map O.subtype) := by
  rw [M.chart_comp_structure, ← c.spec_map_const]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.exists_nonzero_integer_specialization k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (chart_hom_on_constants M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.exists_clear_chart_denominator O k s
        exact ⟨(M.exists_nonzero_integer_specialization k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (chart_hom_on_constants M hα k o)).trans (h.trans (map_specialization_eq_eval M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (coordinate_injective_1 M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.exists_nonzero_integer_specialization k).comp C)
    (c.const k) (RingHom.ext fun o => (chart_hom_on_constants M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem AffineRatioCover.exists_affine_chart_preimage (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem filtration_step_inf_eq : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = spec_map (α k) ≫ M.exists_chart_for_parameter_fiber k := by
  refine glue_morphisms_of_affine_point_agreement _ c.exists_affine_chart_preimage _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.exists_rescaled_parameter_bounds (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [chart_hom_on_constants M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [specialize_variable_eq_ratio M hα] using h2 i
  rwa [spec_map_comp_2, spec_map_comp_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = spec_map (α k) ≫ M.exists_chart_for_parameter_fiber k)
include hj

private theorem preimage_chart_range (k : ι) : j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.exists_affine_chart_preimage x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← specialize_variable_eq_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem generic_fiber_is_pullback [Fintype ι] :
    IsPullback j Y.hom M.space.hom (spec_map O.subtype) :=
  scheme_descent_along_open_cover M.exists_chart_for_parameter_fiber M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_range M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (chart_is_pullback M hα)

end AffineRatioCover

variable {K : faltings_data} {A : AbelianVariety_2 K} {ι : Type} {c : AffineRatioCover A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_proper_flat_model [Fintype ι] (c : AffineRatioCover A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), ProperFlatModel c G j := by
  obtain ⟨M⟩ := PolynomialSchemeCharts.nonempty_blowup_comparison _ (c.homogeneous_component_mem_ideal O)
  choose α hα using fun k => M.lift k _ (c.value_1 O k) ((eval₂Hom_X' _ _ _).trans (c.tangent_minor_self_eq_one k))
    (c.section_eq_zero_of_values_zero O k)
  obtain ⟨j, hj⟩ := filtration_step_inf_eq M hα
  have h_loc_12184 : ∀ {F : Type} [Field F] {i : K →+* F} (P : integral_realization_type A i) {k},
    ⊤ ≤ P.point_morphism ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, eval_section_at_point P.point_morphism _ s = a s) ∧
        spec_map (a.comp (α k)) ≫ M.exists_chart_for_parameter_fiber k = P.point_morphism ≫ j ∧
        ∀ p, a (α k (M.exists_nonzero_integer_specialization k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := spec_point_value_comp_from_spec (c.affine k) hk
    refine ⟨sections_to_point hk, section_value_eq_affine_eval hk, ?_, fun p => ?_⟩
    · rw [spec_map_comp_2, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [map_specialization_eq_eval M hα, c.map_bivariate_value,
        c.constant_coeff_eq_algebra_map ((congrArg (· ≫ _) r).trans (Over.w P.point_morphism_1))]
  have exists_chart_for_parameter_fiber : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.represents_in_ratio_cover P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * eval_section_at_point P _ (c.ratio k l) := fun h k hk =>
    have := AffineCoordinateCover.has_point_coordinates.exists_chart_for_parameter_fiber ⟨c.domain, c.ratio, c.affine, c.cover, c.tangent_minor_self_eq_one,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, generic_fiber_is_pullback M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.exists_chart_for_parameter_fiber M.cover)
      (flat_chart_composite M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.exists_chart_for_parameter_fiber k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := exists_spec_map_factorization_1 _ hU
    have hk : ⊤ ≤ P.point_morphism ⁻¹ᵁ c.domain k := by
      rw [← preimage_chart_range M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (spec_map R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_loc_12184 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← spec_map_comp_2] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.tangent_minor_self_eq_one, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← specialize_variable_eq_ratio M hα]
    exact (RingHom.congr_fun (spec_map_injective h1) _).symm ▸ (φ (M.exists_nonzero_integer_specialization k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := exists_chart_for_parameter_fiber hx k hk
    obtain ⟨a, ha, h3, h4⟩ := h_loc_12184 P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.exists_theta_mem_mul_with_smul_identity k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show eval_section_at_point P.point_morphism _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨spec_map ((a.comp (α k)).codRestrict R mem) ≫ M.exists_chart_for_parameter_fiber k, by
      rw [← Category.assoc, ← spec_map_comp_2]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.exists_chart_for_parameter_fiber k ''ᵁ ⊤, k, (sections_on_open_image _).comp (M.exists_nonzero_integer_specialization k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (scheme_map_surjective_1 _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.exists_theta_mem_mul_with_smul_identity k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_chart_range M hα hj]
    · obtain ⟨hk', hx'⟩ := exists_chart_for_parameter_fiber hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_loc_12184 P hk'
      rw [← h3]
      refine ((le_preimage_and_section_value_spec_map_comp _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open NumberField CategoryTheory

theorem number_field_finite_type_property : arithmetic_geometry_hypothesis := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRing_1 w)) := by
    rw [localRing_1, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_proper_flat_model c (localRing_1 w)
  obtain ⟨d, hd⟩ := h.exists_valuation_bound_of_proper_flat law
  obtain ⟨_, k⟩ := h.exists_group_pullback_iso hd
  exact ⟨Grp.mk G, h.proper, h.jacobian_common_zero (h.reduced_residue_pullback hπ law), k⟩

end NumberFieldEmbeddings_1
