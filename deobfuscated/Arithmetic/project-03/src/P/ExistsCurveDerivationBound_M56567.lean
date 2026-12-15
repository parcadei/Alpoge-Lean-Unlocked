import P.HasDerivAtChartAffineLine_M36279
import P.NonsingularOfDiscriminantNeZero_M58582

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.smooth_weierstrass_model_of_unit_discriminant
open Dual AlgebraicGeometry NumberField Neron_1 int_106 PairedCoreHypotheses is_dependent_over_set MvPolynomial CategoryTheory Limits

private theorem glue_morphisms_of_affine_point_agreement {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem scheme_descent_along_open_cover {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section AffineRatioCover
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : NumberFieldEmbeddings_1.AffineRatioCover Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def chart_rat_hom (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem spec_map_chart_rat_hom (k : ι) : Eff_100.specMap_1 (chart_rat_hom c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def differential_expression (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((chart_rat_hom c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    Eff_100.specMap_1 (a.comp b) = Eff_100.specMap_1 a ≫ Eff_100.specMap_1 b := by
  rw [Eff_100.specMap_1, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem spec_map_injective {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : Eff_100.specMap_1 a = Eff_100.specMap_1 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem chart_rat_hom_comp_eq {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (Eff_100.specMap_1 a ≫ (c.affine k).fromSpec) ≫ Y.hom = Eff_100.specMap_1 e) : a.comp (chart_rat_hom c k) = e :=
  spec_map_injective (by rw [spec_map_comp_2, spec_map_chart_rat_hom, ← h, Category.assoc])

private theorem chart_ratio_unit_and_transition {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : Eff_100.specMap_1 a ≫ (c.affine k).fromSpec = Eff_100.specMap_1 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (chart_rat_hom c k) = b.comp (chart_rat_hom c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, complex_linear_part_basis⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine k) a
  obtain ⟨hl, antilinear_part_eq⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine l) b
  refine ⟨?_, chart_rat_hom_comp_eq c ?_, fun i => ?_⟩
  · rw [← complex_linear_part_basis, ← is_dependent_over_set.SchemeGeometry_5.is_unit_at_iff_valuation_eq_one hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_map_comp_2, spec_map_chart_rat_hom, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← complex_linear_part_basis, ← complex_linear_part_basis, ← antilinear_part_eq]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem map_differential_expression {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (differential_expression c O k p) =
      eval₂ ((a.comp (chart_rat_hom c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem exists_denominator_differential_expression [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * chart_rat_hom c k (algebraMap O K o) = differential_expression c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (chart_rat_hom c k) (c.ratio k) := by
    have := hp _ (chart_rat_hom c k) (Over.homMk (Eff_100.specMap_1 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [Eff_100.specMap_1, ← spec_map_chart_rat_hom])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, differential_expression, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (differential_expression c O k) p', map_mul (differential_expression c O k) q', ← hp, ← hq, eval₂_add]
    simp only [differential_expression, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, differential_expression, eval₂Hom_X']
    ring

private theorem exists_affine_chart_preimage (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : NumberFieldEmbeddings_1.PolynomialSchemeCharts I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.exists_nonzero_integer_specialization k) = differential_expression c O k)
include hα

private theorem map_specialization_eq_eval (k : ι) (p : MvPolynomial ι O) : α k (M.exists_nonzero_integer_specialization k p) = differential_expression c O k p :=
  RingHom.congr_fun (hα k) p

private theorem specialize_variable_eq_ratio (k i : ι) : α k (M.exists_nonzero_integer_specialization k (X i)) = c.ratio k i :=
  (map_specialization_eq_eval M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem chart_hom_on_constants (k : ι) (o : O) : α k (M.exists_nonzero_integer_specialization k (C o)) = chart_rat_hom c k (algebraMap O K o) :=
  (map_specialization_eq_eval M hα k _).trans (eval₂Hom_C _ _ _)

private theorem chart_is_pullback [Nontrivial O] [IsFractionRing O K]
    (exists_det_difference_representation : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.exists_nonzero_integer_specialization k (C o) * s = 0) (k : ι) :
    IsPullback (Eff_100.specMap_1 (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.exists_chart_for_parameter_fiber k ≫ M.space.hom)
      (Eff_100.specMap_1 (algebraMap O K)) := by
  rw [M.chart_comp_structure, ← spec_map_chart_rat_hom]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.exists_nonzero_integer_specialization k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (chart_hom_on_constants M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (chart_rat_hom c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := exists_denominator_differential_expression c O k s
        exact ⟨(M.exists_nonzero_integer_specialization k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (chart_hom_on_constants M hα k o)).trans (h.trans (map_specialization_eq_eval M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := exists_det_difference_representation k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.exists_nonzero_integer_specialization k).comp C)
    (chart_rat_hom c k) (RingHom.ext fun o => (chart_hom_on_constants M hα k o).symm) (nonZeroDivisors O))

private theorem filtration_step_inf_eq : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = Eff_100.specMap_1 (α k) ≫ M.exists_chart_for_parameter_fiber k := by
  refine glue_morphisms_of_affine_point_agreement _ (exists_affine_chart_preimage c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := chart_ratio_unit_and_transition c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [chart_hom_on_constants M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [specialize_variable_eq_ratio M hα] using h2 i
  rwa [spec_map_comp_2, spec_map_comp_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = Eff_100.specMap_1 (α k) ≫ M.exists_chart_for_parameter_fiber k)
include hj

private theorem preimage_chart_range (k : ι) : j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := exists_affine_chart_preimage c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← specialize_variable_eq_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem generic_fiber_is_pullback [Nontrivial O] [IsFractionRing O K]
    (exists_det_difference_representation : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.exists_nonzero_integer_specialization k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (Eff_100.specMap_1 (algebraMap O K)) :=
  scheme_descent_along_open_cover M.exists_chart_for_parameter_fiber M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_range M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (chart_is_pullback M hα exists_det_difference_representation)

end AffineRatioCover

section Cubic
variable {O : Type} [CommRing O]

private theorem weierstrass_polynomial_homogeneous (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneous_component_mem_principal {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def exists_curve_derivation_bound {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : SmoothCoordinateFrame Y ι) : NumberFieldEmbeddings_1.AffineRatioCover Y ι :=
  ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : Equ_100} [Algebra O K] {A : Abe_100 K} {c : SmoothCoordinateFrame A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem differential_expression_weierstrass_eq_zero (hA : PadicRowComparison A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    differential_expression (exists_curve_derivation_bound c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.vanishing_of_homogeneous_saturation k) (RingHom.id _)
  let P : WittCoordinateLift A (chart_rat_hom (exists_curve_derivation_bound c) k) := Additive.ofMul (Over.homMk
    (Eff_100.specMap_1 (RingHom.id _) ≫ (c.vanishing_of_homogeneous_saturation k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (Eff_100.specMap_1 (RingHom.id _) ≫ ·) (spec_map_chart_rat_hom (exists_curve_derivation_bound c) k).symm).trans
        ((spec_map_comp_2 (RingHom.id _) (chart_rat_hom (exists_curve_derivation_bound c) k)).symm.trans
          (congrArg Eff_100.specMap_1 (RingHom.id_comp _))))))
  have h1 : c.EtaleSolution P.derivation_compatibility_of_realizations fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (chart_rat_hom (exists_curve_derivation_bound c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem map_mem_chart_ideal (hA : PadicRowComparison A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : differential_expression (exists_curve_derivation_bound c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c hP k
  have hk' := hk.2 u
  have r := is_dependent_over_set.SchemeGeometry_5.rep (c.vanishing_of_homogeneous_saturation k) hk'
  have hc : (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk').comp (chart_rat_hom (exists_curve_derivation_bound c) k) = π.comp C :=
    chart_rat_hom_comp_eq (exists_curve_derivation_bound c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have specialize_coefficients : (fun i => is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk' ((exists_curve_derivation_bound c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.derivation_compatibility_of_realizations (c.U k) (c.t k i) := hy u i
    exact (is_dependent_over_set.SchemeGeometry_5.eval_eq_quadratic_remainder hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc specialize_coefficients).symm.trans
      ((map_differential_expression (exists_curve_derivation_bound c) O (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk') p).symm.trans ((congrArg (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem exists_nonzero_multiplier_mem_ideal {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, def_101, h_le_1058, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, ist_100, h_loc_17390, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have complex_linear_part_basis : map (algebraMap O F) a' = a * C (algebraMap O F def_101) := by rw [← map_C]; exact ha.symm
  have antilinear_part_eq : map (algebraMap O F) b' = b * C (algebraMap O F ist_100) := by rw [← map_C]; exact hb.symm
  refine ⟨def_101 * ist_100, mul_mem h_le_1058 h_loc_17390, ?_⟩
  have e : C (def_101 * ist_100) * p = C ist_100 * a' * f + C def_101 * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, complex_linear_part_basis, antilinear_part_eq, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem weierstrass_chart_smooth_of_unit_discriminant (hS : smooth_weierstrass_chart) (hΔ : IsUnit W.Δ)
    (M : NumberFieldEmbeddings_1.PolynomialSchemeCharts (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.exists_nonzero_integer_specialization k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.exists_nonzero_integer_specialization k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.exists_nonzero_integer_specialization k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.exists_theta_mem_mul_with_smul_identity k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.frobenius_lift_approximation k _ (Ideal.subset_span rfl)
      · show M.exists_nonzero_integer_specialization k (X k - 1) = 0
        rw [map_sub, M.eval_variable_eq_one, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem smooth_chart_algebraicity (hS : smooth_weierstrass_chart) (hΔ : IsUnit W.Δ) (M : NumberFieldEmbeddings_1.PolynomialSchemeCharts (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.exists_chart_for_parameter_fiber k ≫ M.space.hom) := by
  rw [M.chart_comp_structure, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact weierstrass_chart_smooth_of_unit_discriminant hS hΔ M k

end Cubic

attribute [local instance] NumberFieldEmbeddings_1.PolynomialSchemeCharts.commRing

theorem exists_local_uniform_crt : smooth_weierstrass_model_of_unit_discriminant := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := NumberFieldEmbeddings_1.PolynomialSchemeCharts.nonempty_blowup_comparison _ (homogeneous_component_mem_principal (weierstrass_polynomial_homogeneous W))
  have wed_100 : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, differential_expression (exists_curve_derivation_bound c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (differential_expression (exists_curve_derivation_bound c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (differential_expression_weierstrass_eq_zero hA k)) hp
  choose α hα using fun k => M.lift k _ (differential_expression (exists_curve_derivation_bound c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (wed_100 k)
  obtain ⟨j, hj⟩ := filtration_step_inf_eq M hα
  have exists_det_difference_representation : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.exists_nonzero_integer_specialization k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.exists_theta_mem_mul_with_smul_identity k s
    obtain ⟨o, ho, hm⟩ := exists_nonzero_multiplier_mem_ideal k W.polynomial p
      (map_mem_chart_ideal hA k p ((map_specialization_eq_eval M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.exists_nonzero_integer_specialization k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.frobenius_lift_approximation k _ (Ideal.subset_span rfl)
    · show M.exists_nonzero_integer_specialization k (X k - 1) = 0
      rw [map_sub, M.eval_variable_eq_one, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.exists_chart_for_parameter_fiber M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (smooth_chart_algebraicity Dual.smooth_weierstrass_chart_holds hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.exists_nonzero_integer_specialization k).comp C).toAlgebra
    haveI := weierstrass_chart_smooth_of_unit_discriminant Dual.smooth_weierstrass_chart_holds hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, height_one_of_maximal_1⟩ := exists_det_difference_representation k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact height_one_of_maximal_1)
  have h_loc_10644 : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, h_loc_10644, generic_fiber_is_pullback M hα hj exists_det_difference_representation, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : Eff_100.specMap_1 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) ≫ ((exists_curve_derivation_bound c).affine k).fromSpec = P.derivation_compatibility_of_realizations :=
    is_dependent_over_set.SchemeGeometry_5.rep ((exists_curve_derivation_bound c).affine k) hk
  have hc : (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk).comp (chart_rat_hom (exists_curve_derivation_bound c) k) = e :=
    chart_rat_hom_comp_eq (exists_curve_derivation_bound c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.derivation_compatibility_of_realizations ≫ j = (Eff_100.specMap_1 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) ≫ ((exists_curve_derivation_bound c).affine k).fromSpec) ≫ j := by rw [r]
      _ = Eff_100.specMap_1 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) ≫ (((exists_curve_derivation_bound c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = Eff_100.specMap_1 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) ≫ (Eff_100.specMap_1 (α k) ≫ M.exists_chart_for_parameter_fiber k) :=
        congrArg (fun g => Eff_100.specMap_1 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) ≫ g) (hj k)
      _ = Eff_100.specMap_1 ((is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk).comp (α k)) ≫ M.exists_chart_for_parameter_fiber k := by
        exact ((congrArg (· ≫ M.exists_chart_for_parameter_fiber k) (spec_map_comp_2 (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk) (chart_hom_on_constants M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, is_dependent_over_set.SchemeGeometry_5.eval_eq_quadratic_remainder hk]
    exact congrArg (y k * is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk ·) (specialize_variable_eq_ratio M hα k i).symm

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.smooth_weierstrass_model_of_unit_discriminant

namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

theorem weierstrass_model_condition_16 : smooth_weierstrass_model_of_unit_discriminant := smooth_weierstrass_model_of_unit_discriminant.exists_local_uniform_crt

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
