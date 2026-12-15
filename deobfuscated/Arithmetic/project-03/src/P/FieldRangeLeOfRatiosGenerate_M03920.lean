import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace exists_unique_group_law

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety_1 k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev extend_by_product (𝒩 : SmoothSeparatedModel A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev exi_113 (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def exists_adjoin_lift (X : Over (Spec (.of R))) : Over.mk ((exi_113 k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : SmoothSeparatedModel A R)

def field_range_le_of_ratios_generate {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ extend_by_product 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma lift_unique_1 {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top = v.left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma point_eq_of_ratios_eq {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : field_range_le_of_ratios_generate 𝒩 P = field_range_le_of_ratios_generate 𝒩 Q) : P = Q :=
  lift_unique_1 𝒩 (congrArg CommaMorphism.left h)

def invariant_eq_prod_one_sub_sq {X : Over (Spec (.of R))} (h : X ⟶ extend_by_product 𝒩) : exi_113 k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma pullback_projection_comp {X : Over (Spec (.of R))} (h : X ⟶ extend_by_product 𝒩) :
    (invariant_eq_prod_one_sub_sq 𝒩 h).left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top = pullback.fst _ _ ≫ h.left := by
  simp [invariant_eq_prod_one_sub_sq]

lemma recover_invariant_morphism {X : Over (Spec (.of R))} (h : X ⟶ extend_by_product 𝒩) : field_range_le_of_ratios_generate 𝒩 (invariant_eq_prod_one_sub_sq 𝒩 h) = exists_adjoin_lift X ≫ h := by
  ext; simp [field_range_le_of_ratios_generate, exists_adjoin_lift]

variable {𝒩}

lemma lift_unique_of_jacobian (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ extend_by_product 𝒩}
    (h : exists_adjoin_lift (k := k) X ≫ f = exists_adjoin_lift X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (invariant_eq_prod_one_sub_sq 𝒩 f).left (Over.w (invariant_eq_prod_one_sub_sq 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (pullback_projection_comp 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (pullback_projection_comp 𝒩 f).symm⟩]

lemma invariant_injective (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ extend_by_product 𝒩}
    (h : invariant_eq_prod_one_sub_sq 𝒩 f = invariant_eq_prod_one_sub_sq 𝒩 g) : f = g :=
  lift_unique_of_jacobian hN (by rw [← recover_invariant_morphism, ← recover_invariant_morphism, h])

lemma exists_morphism_of_invariant (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : exi_113 k X ⟶ A.toOver) : ∃ f : X ⟶ extend_by_product 𝒩, invariant_eq_prod_one_sub_sq 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, lift_unique_1 𝒩 (by rw [pullback_projection_comp]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety_1 k}

instance smooth_over_tensor {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance smooth_over_unit {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance smooth_extend_by_product (𝒩 : SmoothSeparatedModel A R) : Smooth (extend_by_product 𝒩).hom := 𝒩.smooth

variable {𝒩 : SmoothSeparatedModel A R}

lemma ratios_generate_of_relative_slope (hB : bounded_polynomial_configuration) [law : GrpObj (extend_by_product 𝒩)] (hL : RelativeSlopeMeasure 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    field_range_le_of_ratios_generate 𝒩 (P * Q) = field_range_le_of_ratios_generate 𝒩 P * field_range_le_of_ratios_generate 𝒩 Q ∧ field_range_le_of_ratios_generate 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = field_range_le_of_ratios_generate 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma adjoin_lift_of_slope_measure (hB : bounded_polynomial_configuration) [law : GrpObj (extend_by_product 𝒩)] (hL : RelativeSlopeMeasure 𝒩 law) :
    exists_adjoin_lift (k := k) (extend_by_product 𝒩 ⊗ extend_by_product 𝒩) ≫ μ = field_range_le_of_ratios_generate 𝒩 (invariant_eq_prod_one_sub_sq 𝒩 (fst _ _) * invariant_eq_prod_one_sub_sq 𝒩 (snd _ _)) := by
  rw [(ratios_generate_of_relative_slope hB hL _ _).1, recover_invariant_morphism, recover_invariant_morphism, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma mee_100 (hN : 𝒩.lang_silverman_conjecture) (hB : bounded_polynomial_configuration) (l₁ l₂ : GrpObj (extend_by_product 𝒩))
    (h₁ : RelativeSlopeMeasure 𝒩 l₁) (h₂ : RelativeSlopeMeasure 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply lift_unique_of_jacobian (k := k) hN
  rw [adjoin_lift_of_slope_measure (law := l₁) hB h₁, adjoin_lift_of_slope_measure (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety_1 k}
  {𝒩 : SmoothSeparatedModel A R}

def smooth_mollifier_commutator_deriv_bound {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : exi_113 k X ⟶ exi_113 k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma extension_comp {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ extend_by_product 𝒩) :
    invariant_eq_prod_one_sub_sq 𝒩 (h ≫ f) = smooth_mollifier_commutator_deriv_bound h ≫ invariant_eq_prod_one_sub_sq 𝒩 f :=
  lift_unique_1 𝒩 (by
    simp only [smooth_mollifier_commutator_deriv_bound, Over.comp_left, Over.homMk_left, Category.assoc, pullback_projection_comp]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.lang_silverman_conjecture) (X : Over (Spec (.of R))) [Smooth X.hom] (u : exi_113 k X ⟶ A.toOver) :
    X ⟶ extend_by_product 𝒩 :=
  (exists_morphism_of_invariant hN u).choose

lemma invariant_extension (hN : 𝒩.lang_silverman_conjecture) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : exi_113 k X ⟶ A.toOver) : invariant_eq_prod_one_sub_sq 𝒩 (ext' hN X u) = u :=
  (exists_morphism_of_invariant hN u).choose_spec

def extended_unit (hN : 𝒩.lang_silverman_conjecture) : 𝟙_ _ ⟶ extend_by_product 𝒩 := ext' hN _ 1

def extended_multiplication (hN : 𝒩.lang_silverman_conjecture) : extend_by_product 𝒩 ⊗ extend_by_product 𝒩 ⟶ extend_by_product 𝒩 :=
  ext' hN _ (invariant_eq_prod_one_sub_sq 𝒩 (fst _ _) * invariant_eq_prod_one_sub_sq 𝒩 (snd _ _))

def exists_bounded_presentation_maps (hN : 𝒩.lang_silverman_conjecture) : extend_by_product 𝒩 ⟶ extend_by_product 𝒩 := ext' hN _ (invariant_eq_prod_one_sub_sq 𝒩 (𝟙 _))⁻¹

lemma invariant_unit_eq_one (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    invariant_eq_prod_one_sub_sq 𝒩 (h ≫ extended_unit hN) = 1 := by
  rw [extension_comp, extended_unit, invariant_extension, MonObj.comp_one]

lemma invariant_product_formula (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} (h : X ⟶ extend_by_product 𝒩 ⊗ extend_by_product 𝒩) :
    invariant_eq_prod_one_sub_sq 𝒩 (h ≫ extended_multiplication hN) = invariant_eq_prod_one_sub_sq 𝒩 (h ≫ fst _ _) * invariant_eq_prod_one_sub_sq 𝒩 (h ≫ snd _ _) := by
  rw [extension_comp, extended_multiplication, invariant_extension, MonObj.comp_mul, ← extension_comp, ← extension_comp]

lemma invariant_comp_inv (hN : 𝒩.lang_silverman_conjecture) {X : Over (Spec (.of R))} (h : X ⟶ extend_by_product 𝒩) :
    invariant_eq_prod_one_sub_sq 𝒩 (h ≫ exists_bounded_presentation_maps hN) = (invariant_eq_prod_one_sub_sq 𝒩 h)⁻¹ := by
  rw [extension_comp, exists_bounded_presentation_maps, invariant_extension, GrpObj.comp_inv, ← extension_comp, Category.comp_id]

abbrev exists_computable_theta_level (hN : 𝒩.lang_silverman_conjecture) : GrpObj (extend_by_product 𝒩) where
  one := extended_unit hN
  mul := extended_multiplication hN
  inv := exists_bounded_presentation_maps hN
  one_mul := invariant_injective hN (by
    rw [invariant_product_formula, whiskerRight_fst, whiskerRight_snd, invariant_unit_eq_one, _root_.one_mul, leftUnitor_hom])
  mul_one := invariant_injective hN (by
    rw [invariant_product_formula, whiskerLeft_fst, whiskerLeft_snd, invariant_unit_eq_one, _root_.mul_one, rightUnitor_hom])
  mul_assoc := invariant_injective hN (by
    rw [invariant_product_formula, whiskerRight_fst, whiskerRight_snd, invariant_product_formula, ← Category.assoc, invariant_product_formula,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      invariant_product_formula, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := invariant_injective hN (by
    rw [invariant_product_formula, lift_fst, lift_snd, invariant_unit_eq_one, ← Category.id_comp (exists_bounded_presentation_maps hN), invariant_comp_inv,
      inv_mul_cancel])
  right_inv := invariant_injective hN (by
    rw [invariant_product_formula, lift_fst, lift_snd, invariant_unit_eq_one, ← Category.id_comp (exists_bounded_presentation_maps hN), invariant_comp_inv,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety_1 k}
  {𝒩 : SmoothSeparatedModel A R}

def exists_computable_bound {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ exi_113 k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma recover_invariant_comp {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ extend_by_product 𝒩) : field_range_le_of_ratios_generate 𝒩 (exists_computable_bound L ≫ invariant_eq_prod_one_sub_sq 𝒩 f) = L ≫ f := by
  ext
  simp only [field_range_le_of_ratios_generate, exists_computable_bound, Over.comp_left, Over.homMk_left, Category.assoc, pullback_projection_comp]
  rw [pullback.lift_fst_assoc]

lemma lang_silverman_pair (hN : 𝒩.lang_silverman_conjecture) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := exists_computable_theta_level hN; field_range_le_of_ratios_generate 𝒩 (P * Q) = field_range_le_of_ratios_generate 𝒩 P * field_range_le_of_ratios_generate 𝒩 Q := by
  let := exists_computable_theta_level hN
  have hP : exists_computable_bound (lift (field_range_le_of_ratios_generate 𝒩 P) (field_range_le_of_ratios_generate 𝒩 Q)) ≫ invariant_eq_prod_one_sub_sq 𝒩 (fst _ _) = P :=
    point_eq_of_ratios_eq 𝒩 (by rw [recover_invariant_comp, lift_fst])
  have hQ : exists_computable_bound (lift (field_range_le_of_ratios_generate 𝒩 P) (field_range_le_of_ratios_generate 𝒩 Q)) ≫ invariant_eq_prod_one_sub_sq 𝒩 (snd _ _) = Q :=
    point_eq_of_ratios_eq 𝒩 (by rw [recover_invariant_comp, lift_snd])
  have e : field_range_le_of_ratios_generate 𝒩 P * field_range_le_of_ratios_generate 𝒩 Q = field_range_le_of_ratios_generate 𝒩 (exists_computable_bound (lift (field_range_le_of_ratios_generate 𝒩 P) (field_range_le_of_ratios_generate 𝒩 Q)) ≫ invariant_eq_prod_one_sub_sq 𝒩 (extended_multiplication hN)) :=
    (recover_invariant_comp _ (extended_multiplication hN)).symm
  rw [e, extended_multiplication, invariant_extension, MonObj.comp_mul, hP, hQ]

lemma lang_silverman_base_change (hN : 𝒩.lang_silverman_conjecture) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := exists_computable_theta_level hN; field_range_le_of_ratios_generate 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := exists_computable_theta_level hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ extend_by_product 𝒩) = field_range_le_of_ratios_generate 𝒩 (exists_computable_bound (toUnit _) ≫ invariant_eq_prod_one_sub_sq 𝒩 (extended_unit hN)) :=
    (recover_invariant_comp _ (extended_unit hN)).symm
  rw [e, extended_unit, invariant_extension, MonObj.comp_one]

variable (𝒩) in
def base_change_morphism [GrpObj (extend_by_product 𝒩)] : A.toOver ⟶ (stable_under_base_changed_endomorphism (algebraMap R k) (Grp.mk (extend_by_product 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma relative_slope_measure_of_bounds (hB : bounded_polynomial_configuration) (hN : 𝒩.lang_silverman_conjecture) : RelativeSlopeMeasure 𝒩 (exists_computable_theta_level hN) := by
  let := exists_computable_theta_level hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (stable_under_base_changed_endomorphism (algebraMap R k) (Grp.mk (extend_by_product 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ extend_by_product 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ base_change_morphism 𝒩) = field_range_le_of_ratios_generate 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (extend_by_product 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [base_change_morphism, field_range_le_of_ratios_generate, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have one_eval : η ≫ base_change_morphism 𝒩 = η[(stable_under_base_changed_endomorphism (algebraMap R k) (Grp.mk (extend_by_product 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (lang_silverman_base_change hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have mul_eval_eq_convolution : μ ≫ base_change_morphism 𝒩 =
      (base_change_morphism 𝒩 ⊗ₘ base_change_morphism 𝒩) ≫ μ[(stable_under_base_changed_endomorphism (algebraMap R k) (Grp.mk (extend_by_product 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact lang_silverman_pair hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := stable_under_base_changed_endomorphism (algebraMap R k) (Grp.mk (extend_by_product 𝒩)))
    (base_change_morphism 𝒩) one_eval mul_eval_eq_convolution, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end exists_unique_group_law

theorem valuation_model_condition_holds : valuation_model_condition_1 := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨exists_unique_group_law.exists_computable_theta_level hN, exists_unique_group_law.relative_slope_measure_of_bounds hB hN,
    fun l hl => exists_unique_group_law.mee_100 hN hB l _ hl (exists_unique_group_law.relative_slope_measure_of_bounds hB hN)⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
