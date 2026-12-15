import P.ProperFlatModel_M80751
import P.VariableMemNegWeight_M21421
import P.Core_M06462

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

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
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : AffineRatioCover Y ι)
  (O : ValuationSubring K)

private noncomputable def AffineRatioCover.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem AffineRatioCover.spec_map_const (k : ι) : specMap_1 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def AffineRatioCover.value_1 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem spec_map_comp_2 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMap_1 (a.comp b) = specMap_1 a ≫ specMap_1 b := by
  rw [specMap_1, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem spec_map_injective {S : Type} [CommRing S] {a b : R →+* S} (h : specMap_1 a = specMap_1 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem AffineRatioCover.constant_coeff_eq_algebra_map {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specMap_1 a ≫ (c.affine k).fromSpec) ≫ Y.hom = specMap_1 e) : a.comp (c.const k) = e :=
  spec_map_injective (by rw [spec_map_comp_2, c.spec_map_const, ← h, Category.assoc])

private theorem AffineRatioCover.exists_rescaled_parameter_bounds {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : specMap_1 a ≫ (c.affine k).fromSpec = specMap_1 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, complex_linear_part_basis⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine k) a
  obtain ⟨hl, antilinear_part_eq⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine l) b
  refine ⟨?_, c.constant_coeff_eq_algebra_map ?_, fun i => ?_⟩
  · rw [← complex_linear_part_basis, ← is_dependent_over_set.SchemeGeometry_5.is_unit_at_iff_valuation_eq_one hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, spec_map_comp_2, c.spec_map_const, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← complex_linear_part_basis, ← complex_linear_part_basis, ← antilinear_part_eq]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem AffineRatioCover.map_bivariate_value {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.value_1 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem AffineRatioCover.exists_pow_mul_mem_subring {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.value_1 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.value_1 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, antilinear_part_eq⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine l) b
  have hk : ⊤ ≤ (specMap_1 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (is_dependent_over_set.SchemeGeometry_5.is_unit_at_iff_valuation_eq_one hl (c.ratio l k)).2 ((antilinear_part_eq _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.exists_rescaled_parameter_bounds (is_dependent_over_set.SchemeGeometry_5.rep (c.affine k) hk).symm
  have : b (c.value_1 O l p) = 0 := by
    rw [c.map_bivariate_value, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      is_dependent_over_set.eval_two_homogeneous_smul hp, ← c.map_bivariate_value, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def AffineRatioCover.valuation_approximation_of_dedekind : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.value_1 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem AffineRatioCover.homogeneous_component_mem_ideal : ∀ p ∈ c.valuation_approximation_of_dedekind O, ∀ n, homogeneousComponent n p ∈ c.valuation_approximation_of_dedekind O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem AffineRatioCover.section_eq_zero_of_values_zero (k : ι) : ∀ p ∈ c.valuation_approximation_of_dedekind O, c.value_1 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.value_1 O k))).2 (fun _ hx => hx.2 k) hp

private theorem AffineRatioCover.exists_clear_chart_denominator (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.value_1 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := is_dependent_over_set.SchemeGeometry_5.from_spec_eval_of_is_affine_open (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specMap_1 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specMap_1, ← c.spec_map_const])) hk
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
  have := M.frobenius_lift_approximation k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.value_1 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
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

private theorem chart_is_pullback [Fintype ι] (k : ι) : IsPullback (specMap_1 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.exists_chart_for_parameter_fiber k ≫ M.space.hom) (specMap_1 O.subtype) := by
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
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.exists_nonzero_integer_specialization k).comp C)
    (c.const k) (RingHom.ext fun o => (chart_hom_on_constants M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem AffineRatioCover.exists_affine_chart_preimage (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem filtration_step_inf_eq : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specMap_1 (α k) ≫ M.exists_chart_for_parameter_fiber k := by
  refine glue_morphisms_of_affine_point_agreement _ c.exists_affine_chart_preimage _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.exists_rescaled_parameter_bounds (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [chart_hom_on_constants M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [specialize_variable_eq_ratio M hα] using h2 i
  rwa [spec_map_comp_2, spec_map_comp_2, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = specMap_1 (α k) ≫ M.exists_chart_for_parameter_fiber k)
include hj

private theorem preimage_chart_range (k : ι) : j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.exists_affine_chart_preimage x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← specialize_variable_eq_ratio M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem generic_fiber_is_pullback [Fintype ι] : IsPullback j Y.hom M.space.hom (specMap_1 O.subtype) :=
  scheme_descent_along_open_cover M.exists_chart_for_parameter_fiber M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((preimage_chart_range M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (chart_is_pullback M hα)

end AffineRatioCover

variable {K : Equ_100} {A : Abe_100 K} {ι : Type} {c : AffineRatioCover A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem exists_proper_flat_model [Fintype ι] (c : AffineRatioCover A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), ProperFlatModel c G j := by
  obtain ⟨M⟩ := PolynomialSchemeCharts.nonempty_blowup_comparison _ (c.homogeneous_component_mem_ideal O)
  choose α hα using fun k => M.lift k _ (c.value_1 O k) ((eval₂Hom_X' _ _ _).trans (c.tangent_minor_self_eq_one k)) (c.section_eq_zero_of_values_zero O k)
  obtain ⟨j, hj⟩ := filtration_step_inf_eq M hα
  have h_loc_12184 : ∀ {F : Type} [Field F] {i : K →+* F} (P : WittCoordinateLift A i) {k}, ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.derivation_compatibility_of_realizations _ s = a s) ∧ specMap_1 (a.comp (α k)) ≫ M.exists_chart_for_parameter_fiber k = P.derivation_compatibility_of_realizations ≫ j ∧
        ∀ p, a (α k (M.exists_nonzero_integer_specialization k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := is_dependent_over_set.SchemeGeometry_5.rep (c.affine k) hk
    refine ⟨is_dependent_over_set.SchemeGeometry_5.embedding_evaluation_linear hk, is_dependent_over_set.SchemeGeometry_5.eval_eq_quadratic_remainder hk, ?_, fun p => ?_⟩
    · rw [spec_map_comp_2, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [map_specialization_eq_eval M hα, c.map_bivariate_value, c.constant_coeff_eq_algebra_map ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have exists_chart_for_parameter_fiber : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.represents_in_ratio_cover P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber ⟨c.domain, c.ratio, c.affine, c.cover, c.tangent_minor_self_eq_one, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, generic_fiber_is_pullback M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.exists_chart_for_parameter_fiber M.cover) (flat_chart_composite M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.exists_chart_for_parameter_fiber k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.exists_chart_for_parameter_fiber k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := is_dependent_over_set.spec_factors_through_open _ hU
    have hk : ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.domain k := by
      rw [← preimage_chart_range M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specMap_1 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_loc_12184 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← spec_map_comp_2] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.tangent_minor_self_eq_one, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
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
      rw [← ha, show ev P.derivation_compatibility_of_realizations _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specMap_1 ((a.comp (α k)).codRestrict R mem) ≫ M.exists_chart_for_parameter_fiber k, by
      rw [← Category.assoc, ← spec_map_comp_2]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.exists_chart_for_parameter_fiber k ''ᵁ ⊤, k, (is_dependent_over_set.open_image_sections_hom _).comp (M.exists_nonzero_integer_specialization k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (is_dependent_over_set.scheme_map_surjective _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.exists_theta_mem_mul_with_smul_identity k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, preimage_chart_range M hα hj]
    · obtain ⟨hk', hx'⟩ := exists_chart_for_parameter_fiber hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_loc_12184 P hk'
      rw [← h3]
      refine ((is_dependent_over_set.spec_map_eval _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end NumberFieldEmbeddings_1
