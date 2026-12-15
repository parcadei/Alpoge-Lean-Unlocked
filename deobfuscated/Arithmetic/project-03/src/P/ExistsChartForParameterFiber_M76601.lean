module

public import P.GeometricDifferentialCondition_M76138

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open AbelianVariety_1 (sectionValue_1 specOver_1)

variable {Y : Scheme.{0}}

private def point_value_alg_hom (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma section_value_eq_point_hom (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : sectionValue_1 p V s = point_value_alg_hom p V h s := by
  simp only [AbelianVariety_1.sectionValue_1, h, ↓reduceDIte, point_value_alg_hom, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma section_value_restrict_1 (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    sectionValue_1 p V' (Y.presheaf.map (homOfLE hle).op s) = sectionValue_1 p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [section_value_eq_point_hom p V' h, section_value_eq_point_hom p V h', point_value_alg_hom, point_value_alg_hom,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma section_value_pullback {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    sectionValue_1 p (f ⁻¹ᵁ V) (f.app V s) = sectionValue_1 (p ≫ f) V s := by
  rw [section_value_eq_point_hom p (f ⁻¹ᵁ V) h, section_value_eq_point_hom (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma section_value_spec_map_4 {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    sectionValue_1 (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [section_value_eq_point_hom _ _ h, point_value_alg_hom]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma mem_basic_open_iff_value_ne_zero (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ sectionValue_1 p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, section_value_eq_point_hom p V h, point_value_alg_hom, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma spec_point_value_comp_from_spec (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (point_value_alg_hom p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [point_value_alg_hom, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def affine_chart_structure_map (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def affine_chart_data (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance affine_chart_comm_ring (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (affine_chart_data A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance affine_chart_algebra (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (affine_chart_data A hW) :=
  (affine_chart_structure_map A hW).hom.toAlgebra

private def exists_chart_for_parameter_fiber (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (affine_chart_data A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma affine_chart_map_comp_structure (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    exists_chart_for_parameter_fiber A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (affine_chart_data A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def affine_point_eval (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    affine_chart_data A hW →+* ℂ :=
  point_value_alg_hom p.left W h

private lemma affine_point_eval_comp_chart (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (affine_point_eval A hW p h)) ≫ exists_chart_for_parameter_fiber A hW = p.left :=
  spec_point_value_comp_from_spec p.left hW h

private lemma affine_point_eval_comp_algebra_map (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (affine_point_eval A hW p h).comp (algebraMap F (affine_chart_data A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((affine_point_eval A hW p h).comp (algebraMap F (affine_chart_data A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← affine_chart_map_comp_structure, ← Category.assoc,
      affine_point_eval_comp_chart, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev affine_open_over_field (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (affine_chart_data A hW ⊗[F] affine_chart_data A hW))))

private lemma left_projection_over_base (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      affine_chart_data A hW →+* affine_chart_data A hW ⊗[F] affine_chart_data A hW)) ≫ exists_chart_for_parameter_fiber A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_chart_data A hW ⊗[F] affine_chart_data A hW))) := by
  rw [Category.assoc, affine_chart_map_comp_structure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma right_projection_over_base (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      affine_chart_data A hW →ₐ[F] affine_chart_data A hW ⊗[F] affine_chart_data A hW).toRingHom) ≫ exists_chart_for_parameter_fiber A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_chart_data A hW ⊗[F] affine_chart_data A hW))) := by
  rw [Category.assoc, affine_chart_map_comp_structure, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def affine_first_projection (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    affine_open_over_field A hW ⟶ A.toOver :=
  Over.homMk _ (left_projection_over_base A hW)

private def affine_second_projection (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    affine_open_over_field A hW ⟶ A.toOver :=
  Over.homMk _ (right_projection_over_base A hW)

private def affine_open_morphism (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    affine_open_over_field A hW ⟶ A.toOver :=
  lift (affine_second_projection A hW) (affine_first_projection A hW ≫ ι) ≫ μ

private def point_on_affine_open (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    affine_chart_data A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { affine_point_eval A hW p h with
    commutes' := fun c => RingHom.congr_fun (affine_point_eval_comp_algebra_map A hW p h) c }

private def affine_tensor_map (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    affine_chart_data A hW ⊗[F] affine_chart_data A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (point_on_affine_open A hW p hp) (point_on_affine_open A hW q hq)).toRingHom

private lemma tensor_point_eval_tmul (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : affine_chart_data A hW) :
    affine_tensor_map A hW p hp q hq (a ⊗ₜ c) = affine_point_eval A hW p hp a * affine_point_eval A hW q hq c :=
  rfl

private lemma tensor_point_eval_comp_algebra_map (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (affine_tensor_map A hW p hp q hq).comp (algebraMap F (affine_chart_data A hW ⊗[F] affine_chart_data A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (point_on_affine_open A hW p hp) (point_on_affine_open A hW q hq)).commutes x

private lemma spec_map_tensor_point_eval (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (affine_tensor_map A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_chart_data A hW ⊗[F] affine_chart_data A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, tensor_point_eval_comp_algebra_map]

private def lift_spec_pair (A : AbelianVariety_1 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : specOver_1 emb ⟶ affine_open_over_field A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (affine_tensor_map A hW p hp q hq))) (spec_map_tensor_point_eval A hW p hp q hq)

private lemma tensor_point_comp_fst (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    lift_spec_pair A hW p hp q hq ≫ affine_first_projection A hW = p := by
  have e : (affine_tensor_map A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      affine_point_eval A hW p hp := by
    ext a
    simp [affine_tensor_map, point_on_affine_open]
  ext1
  change Spec.map (CommRingCat.ofHom (affine_tensor_map A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ exists_chart_for_parameter_fiber A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, affine_point_eval_comp_chart]

private lemma tensor_point_comp_snd (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver_1 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver_1 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    lift_spec_pair A hW p hp q hq ≫ affine_second_projection A hW = q := by
  have e : (affine_tensor_map A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      affine_chart_data A hW →ₐ[F] affine_chart_data A hW ⊗[F] affine_chart_data A hW).toRingHom = affine_point_eval A hW q hq := by
    ext c
    simp [affine_tensor_map, point_on_affine_open]
  ext1
  change Spec.map (CommRingCat.ofHom (affine_tensor_map A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      affine_chart_data A hW →ₐ[F] affine_chart_data A hW ⊗[F] affine_chart_data A hW).toRingHom) ≫ exists_chart_for_parameter_fiber A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, affine_point_eval_comp_chart]

private lemma affine_pair_comp_projection (A : AbelianVariety_1 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.poi_100 emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    lift_spec_pair A hW _ hp _ hq ≫ affine_open_morphism A hW = Additive.toMul (Q - P) := by
  rw [affine_open_morphism, ← Category.assoc, comp_lift, tensor_point_comp_snd, ← Category.assoc,
    tensor_point_comp_fst]
  rfl

private lemma eventually_mem_affine_chart (A : AbelianVariety_1 F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.poi_100 emb) (has_100 : ℂ → A.poi_100 emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (h_loc_11649 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (has_100 x)).left ⁻¹ᵁ W)
    (exists_chain_preimage : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue_1 (Additive.toMul (has_100 x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (has_100 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => sectionValue_1 (Additive.toMul (has_100 x - P)).left U s) 0 0 := by
  classical
  let Φ : affine_chart_data A hW ⊗[F] affine_chart_data A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (has_100 x)).left ⁻¹ᵁ W then
      affine_tensor_map A hW (Additive.toMul P) hP (Additive.toMul (has_100 x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => affine_point_eval A hW (Additive.toMul P) hP a *
          sectionValue_1 (Additive.toMul (has_100 x)).left W c := by
        filter_upwards [h_loc_11649] with x hx
        simp only [Φ, hx, ↓reduceDIte, tensor_point_eval_tmul]
        congr 1
        exact (section_value_eq_point_hom _ W hx c).symm
      simpa using
        ((exists_chain_preimage c).const_mul (affine_point_eval A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [h_loc_11649] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have tan_101 : ⊤ ≤ (Additive.toMul (has_100 0)).left ⁻¹ᵁ W := h_loc_11649.self_of_nhds
  have has_matrix_derivative_at_ratio := affine_pair_comp_projection A hW P (has_100 0) hP tan_101
  have h_loc_8439 : (lift_spec_pair A hW _ hP _ tan_101).left.base (default : Spec (.of ℂ)) ∈
      (affine_open_morphism A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← has_matrix_derivative_at_ratio] at this
    exact this
  obtain ⟨r, h_mem_2136, hr0⟩ := (isAffineOpen_top (Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW))))
    |>.exists_basicOpen_le (V := (affine_open_morphism A hW).left ⁻¹ᵁ U) ⟨_, h_loc_8439⟩ trivial
  have com_102 : ∀ x (hq : ⊤ ≤ (Additive.toMul (has_100 x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW)), ⊤)),
      sectionValue_1 (lift_spec_pair A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change sectionValue_1 (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [section_value_spec_map_4]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (has_100 x)).left ⁻¹ᵁ W),
      (⊤ ≤ (lift_spec_pair A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (mem_basic_open_iff_value_ne_zero (V := ⊤) (lift_spec_pair A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [com_102 x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 tan_101).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have eva_108 : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE h_mem_2136).op ((affine_open_morphism A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => sectionValue_1 (Additive.toMul (has_100 x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [h_loc_11649, eva_108] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := affine_pair_comp_projection A hW P (has_100 x) hP hq
    have halg : ∀ y, sectionValue_1 (lift_spec_pair A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW)), ⊤)
          Γ(Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW)),
            (Spec (.of (affine_chart_data A hW ⊗[F] affine_chart_data A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← com_102 x hq y]
      exact section_value_restrict_1 _ (Scheme.basicOpen_le _ r) hm y
    have hs : sectionValue_1 (lift_spec_pair A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE h_mem_2136).op ((affine_open_morphism A hW).left.app U s)) =
        sectionValue_1 (Additive.toMul (has_100 x - P)).left U s := by
      rw [section_value_restrict_1 _ h_mem_2136 hm,
        section_value_pullback _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ h_mem_2136)), ← hd]
      rfl
    have v := congrArg (point_value_alg_hom (lift_spec_pair A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← section_value_eq_point_hom _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem scheme_matrix_field_criterion : scheme_differential_condition_1 := by
  intro F _ A emb U t u N M hM parabolic_lie_automorphism_exp_of_nilpotent_ad hN W _ hW z₀ hz₀ v wed_100
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.poi_100 emb := A.matrix_period_point u N M z₀
  let has_100 : ℂ → A.poi_100 emb := fun x => A.matrix_period_point u N M (z₀ + x • v)
  have h_loc_95 : ∀ x, has_100 x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have h_loc_11649 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (has_100 x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have exists_chain_preimage : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue_1 (Additive.toMul (has_100 x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad.analytic_ball_subalgebra W c
    have h_mem_2308 : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have h_loc_13355 := (hdiff.differentiableAt (hopen.mem_nhds h_mem_2308)).comp z₀ L.differentiableAt
    have h_loc_24996 : (fun z => sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W c) =
        (fun z => sectionValue_1 (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W c)
        (fderiv ℂ (fun z => sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W c) z₀)
        z₀ := by
      rw [h_loc_24996]
      exact h_loc_13355.hasFDerivAt
    have h_loc_17868 : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) h_loc_17868 (by simp)
    rw [hcon c] at this
    exact this
  have h_loc_10578 : ⊤ ≤ (Additive.toMul (has_100 0 - P)).left ⁻¹ᵁ U := by
    rw [h_loc_95, zero_smul]
    exact parabolic_lie_automorphism_exp_of_nilpotent_ad.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => sectionValue_1 (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := eventually_mem_affine_chart A hW P has_100 hP h_loc_11649 exists_chain_preimage (t i) h_loc_10578
    simpa only [h_loc_95] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := parabolic_lie_automorphism_exp_of_nilpotent_ad.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have height_cons_one_le_sum : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have h_le_1258 : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) wed_100
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h_le_1258, height_cons_one_le_sum⟩)

end w_arith.AbelianHeights_1
