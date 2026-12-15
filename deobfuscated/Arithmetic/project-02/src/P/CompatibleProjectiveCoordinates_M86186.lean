module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial TensorProduct

private theorem specialization_of_alg_hom {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : is_specialization_over E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [intermediate_field_condition_108.aeval_alg_hom_apply] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem specialization_of_injective_algebra_map {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    is_specialization_over E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let mem_period_index_set : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let h_mem_1110 : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have h_le_2527 : ∀ a, mem_period_index_set (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have h_ne_zero_686 : ∀ a, h_mem_1110 (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let exists_continuous_polynomial_divided_difference : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have uniform_intermediate_valuation_condition_1 : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a exists_continuous_polynomial_divided_difference) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have h_inj_93 : Function.Injective mem_period_index_set := by
    refine (injective_iff_map_eq_zero mem_period_index_set).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg mem_period_index_set (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, h_le_2527] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := specialization_of_alg_hom mem_period_index_set h_inj_93 h_mem_1110
    (Sum.elim (fun l => IsLocalization.mk' B (w l) exists_continuous_polynomial_divided_difference) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [uniform_intermediate_valuation_condition_1 mem_period_index_set _ (by rwa [h_le_2527]), h_le_2527, h_le_2527]
    | inr l => simp only [Sum.elim_inr]; rw [h_le_2527]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [uniform_intermediate_valuation_condition_1 h_mem_1110 _ (by rwa [h_ne_zero_686]), h_ne_zero_686, h_ne_zero_686]
    | inr l => simp only [Sum.elim_inr]; rw [h_ne_zero_686]

private theorem tensor_product_coordinate_relation {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem aeval_mem_of_integral_coeffs {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem compatible_projective_coordinates {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [Algebra k K] {P : ω.FieldValuedPoint K} {x y : Fin (r + 1) → K} (hx : P.BaseChangeCompatibility x)
    (hy : P.BaseChangeCompatibility y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem trdeg_le_of_algebraic_generators {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (wed_100 : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have h_loc_12629 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have constantH_1 : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, h_loc_12629 j⟩
  let g' : p → F := fun j => ⟨g j, constantH_1 j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have is_unit_of_matrix_base_change : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq is_unit_of_matrix_base_change)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (wed_100 j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_loc_12629)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem algebraic_over_adjoin_image {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section PairedFrameCondition

variable (S : SmoothHomogeneousPresentation) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem injective_algebra_map_specialization {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.FieldValuedPoint K} {p q : S.G.FieldValuedPoint M}
    (z z' : Fin (S.r + 1) → A) (hP : P.BaseChangeCompatibility fun l => i (z l)) (hp : p.BaseChangeCompatibility fun l => φ (z l))
    (hQ : Q.BaseChangeCompatibility fun l => i (z' l)) (hq : q.BaseChangeCompatibility fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).BaseChangeCompatibility (fun l => i (w l)) ∧ (p + q).BaseChangeCompatibility fun l => φ (w l) := by
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps i hi φ
  exact (blo_104 _ _).1 (J.add_mem ((blo_104 P p).2 ⟨z, hP, hp⟩) ((blo_104 Q q).2 ⟨z', hQ, hq⟩))

private theorem tensor_embedding_coordinate_compatibility (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.FieldValuedPoint C}
    {dot_product_ad_eq : Fin (S.r + 1) → C} (hκ : κ.BaseChangeCompatibility dot_product_ad_eq) {h_loc_18639 : Fin (S.r + 1)} (h_loc_19498 : dot_product_ad_eq h_loc_18639 = 1) (δ : S.G.FieldValuedPoint L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.FieldValuedPoint M}
    {x y : Fin (S.r + 1) → M} (hX : X.BaseChangeCompatibility x) (hxo : x h_loc_18639 = 1) (hη : η.BaseChangeCompatibility y) (hyo : y h_loc_18639 = 1)
    (hκη : κ.Specialises_1 S.E η) (h_arg_12630 : δ.Specialises_1 S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).BaseChangeCompatibility x₂ ∧ x₂ h_loc_18639 = 1 ∧
      is_specialization_over S.E (Sum.elim x₂ fun l => i (dot_product_ad_eq l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, h_loc_15550, h_arg_2986, h_lt_401, -, -, hs⟩ := h_arg_12630.exists_siegel_combination_matrix S.homogeneous
  obtain ⟨h_arg_4615, h_arg_870⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) dot_product_ad_eq y
    ((HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing hκ hη h_loc_19498 hyo).1 hκη)
  obtain ⟨h_arg_9569, h_ne_zero_1024⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ h_loc_15550 hs
  let A := (aeval dot_product_ad_eq : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_loc_23023 : Function.Injective iR := tensor_product_coordinate_relation i i' hi dot_product_ad_eq ξ
  let h_loc_19915 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap h_arg_4615 h_arg_9569
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨dot_product_ad_eq l, MvPolynomial.X l, aeval_X dot_product_ad_eq l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (dot_product_ad_eq l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have spe_100 : ∀ l, h_loc_19915 (z l) = y l := fun l => by simp [h_loc_19915, z, h_arg_870]
  have finite_prime_condition_of_max_valuation_diff : ∀ l, h_loc_19915 (z' l) = h_loc_15550 l := fun l => by simp [h_loc_19915, z', h_ne_zero_1024]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).BaseChangeCompatibility fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.base_change_compatibility_map S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).BaseChangeCompatibility fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.base_change_compatibility_map S.homogeneous (i'.restrictScalars S.k) h_arg_2986
  have hp : η.BaseChangeCompatibility fun l => h_loc_19915 (z l) := by simpa only [spe_100] using hη
  have hq : (X - η).BaseChangeCompatibility fun l => h_loc_19915 (z' l) := by simpa only [finite_prime_condition_of_max_valuation_diff] using h_lt_401
  obtain ⟨w, hw1, exists_norm_reduction⟩ := injective_algebra_map_specialization S iR h_loc_23023 h_loc_19915 z z' hP hp hQ hq
  rw [add_sub_cancel] at exists_norm_reduction
  obtain ⟨u, -, hxu⟩ := exists_norm_reduction.exists_nonzero_smul_of_common_image hX
  have hxl : ∀ l, x l = u * h_loc_19915 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * h_loc_19915 (w h_loc_18639) = 1 := (hxl h_loc_18639).symm.trans hxo
  have h_le_1971 : h_loc_19915 (w h_loc_18639) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w h_loc_18639) ≠ 0 := fun h => h_le_1971 (by rw [h_loc_23023 (h.trans (map_zero iR).symm), map_zero])
  have hspec := specialization_of_injective_algebra_map iR h_loc_23023 h_loc_19915 (w h_loc_18639) h_le_1971 w z
  have hx' : ∀ l, h_loc_19915 (w l) / h_loc_19915 (w h_loc_18639) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, spe_100] at hspec
  refine ⟨fun l => iR (w l) / iR (w h_loc_18639), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem point_coordinates_over_common_extension (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.FieldValuedPoint C}
    {dot_product_ad_eq : Fin (S.r + 1) → C} (hκ : κ.BaseChangeCompatibility dot_product_ad_eq) {δ : S.G.FieldValuedPoint L} {b : Fin (S.r + 1) → L} (hb : δ.BaseChangeCompatibility b)
    {h_loc_18639 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).BaseChangeCompatibility x₂) (hxo : x₂ h_loc_18639 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (dot_product_ad_eq l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (dot_product_ad_eq l)) fun l => i' (b l)))
  let A := (aeval dot_product_ad_eq : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_loc_23023 : Function.Injective iR := tensor_product_coordinate_relation i i' hi dot_product_ad_eq b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨dot_product_ad_eq l, MvPolynomial.X l, aeval_X dot_product_ad_eq l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).BaseChangeCompatibility fun l => iR (z l) := by
    simpa [iR, z] using S.G.base_change_compatibility_map S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).BaseChangeCompatibility fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.base_change_compatibility_map S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := injective_algebra_map_specialization S iR h_loc_23023 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval dot_product_ad_eq p) * i' (aeval b p') ∈ V
      rw [← intermediate_field_condition_108.aeval_alg_hom_apply, ← intermediate_field_condition_108.aeval_alg_hom_apply]
      exact mul_mem (aeval_mem_of_integral_coeffs V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (aeval_mem_of_integral_coeffs V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.exists_nonzero_smul_of_common_image h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w h_loc_18639) = 1 := (hxl h_loc_18639).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end PairedFrameCondition

variable (S : SmoothHomogeneousPresentation) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem base_change_coordinate_relation (δ : S.G.FieldValuedPoint L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.BaseChangeCompatibility b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (tripotent_period_estimate : S.G.FieldValuedPoint Ω) (h_loc_18639 : Fin (S.r + 1)) (definable_exists_of_reindexing : Fin (S.r + 1) → Ω) (hx : tripotent_period_estimate.BaseChangeCompatibility definable_exists_of_reindexing) (hxo : definable_exists_of_reindexing h_loc_18639 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => definable_exists_of_reindexing t)
    (κ : S.G.FieldValuedPoint C) (dot_product_ad_eq : Fin (S.r + 1) → C) (hκ : κ.BaseChangeCompatibility dot_product_ad_eq) (h_loc_19498 : dot_product_ad_eq h_loc_18639 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (dot_product_ad_eq '' ↑(T₀ \ t))) (dot_product_ad_eq l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.Specialises_1 S.E (tripotent_period_estimate - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.FieldValuedPoint M) (x : Fin (S.r + 1) → M) (hX : X.BaseChangeCompatibility x) (h_arg_2222 : x h_loc_18639 = 1)
    (η : S.G.FieldValuedPoint M) (y : Fin (S.r + 1) → M) (hκη : κ.Specialises_1 S.E η) (h_arg_12630 : δ.Specialises_1 S.E (X - η))
    (hη : η.BaseChangeCompatibility y) (hyo : y h_loc_18639 = 1) :
    is_specialization_over S.E (Sum.elim definable_exists_of_reindexing fun l => algebraMap C Ω (dot_product_ad_eq l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have parameter_pos_1 := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have h_le_2181 : κ.Specialises_1 S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    HomogeneousCoefficientSystem.FieldValuedPoint.point_specialization_of_base_change (AlgHom.id S.E C) (fun _ _ h => h) ι dot_product_ad_eq (by simpa using hκ)
      (by simpa [← hι] using parameter_pos_1)
  obtain ⟨x₂, hx₂, h_arg_402, hgen⟩ := tensor_embedding_coordinate_compatibility S i i' hi hκ h_loc_19498 δ hx hxo parameter_pos_1
    (by simp [h_loc_19498]) h_le_2181 hδ
  obtain ⟨x₂', hx₂', h_arg_3586, h_loc_18392⟩ := tensor_embedding_coordinate_compatibility S i i' hi hκ h_loc_19498 δ hX h_arg_2222 hη hyo hκη h_arg_12630
  obtain rfl := compatible_projective_coordinates hx₂' hx₂ h_arg_3586 h_arg_402
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (dot_product_ad_eq s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (dot_product_ad_eq l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (algebraic_over_adjoin_image i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (algebraic_over_adjoin_image i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have wed_100 : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (dot_product_ad_eq l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (point_coordinates_over_common_extension S i i' hi hκ hb hx₂' h_arg_3586 l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have height_linear_forms_le := trdeg_le_of_algebraic_generators _ g wed_100
  have hei_109 : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim definable_exists_of_reindexing fun l => algebraMap C Ω (dot_product_ad_eq l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim definable_exists_of_reindexing fun l => algebraMap C Ω (dot_product_ad_eq l)))
    let f : T₀ → F := fun s => ⟨definable_exists_of_reindexing s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (dot_product_ad_eq l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim definable_exists_of_reindexing fun l => algebraMap C Ω (dot_product_ad_eq l)))) := by
    refine height_linear_forms_le.trans (le_trans ?_ hei_109)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact h_loc_18392 q (intermediate_field_condition_108.relations_of_trdeg _ _ hgen ht q hq)

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
