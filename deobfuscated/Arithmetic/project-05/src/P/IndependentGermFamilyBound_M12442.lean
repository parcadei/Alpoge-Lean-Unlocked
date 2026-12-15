import P.TenVariableDegreeInduction_M07836
import P.ApproximateTranslationWeightBound_M74813

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture
namespace NumberFieldEmbeddings_1

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def exists_witt_lift_of_fixed : Prop :=
  ∀ (K : faltings_data) (A : AbelianVariety_2 K) (P : faltings_model_data A), (∀ s : faltings_field_data K,
  s • P = P) →
  ∃ Q : integral_realization_type A (RingHom.id K), integral_realization_type.map_abelian_variety_points A (algebraMap K base_field) rfl Q = P

def exists_abelian_variety_full_torsion : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : faltings_data) (_ : NumberField K) (A : AbelianVariety_2 K),
  faltings_bound A = g ∧
  {P : integral_realization_type A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem extension_ring_criterion : exists_witt_lift_of_fixed := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of base_field)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.point_morphism x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.point_morphism (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.point_morphism := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K base_field) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.point_morphism_1)
  have mem (z : R) : a z ∈ K := mem_of_fixed_by_galois_1 K fun s => by
    have k : spec_map (s.1 : base_field →+* base_field) ≫ P.point_morphism = P.point_morphism :=
      congrArg integral_realization_type.point_morphism (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of base_field => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), integral_realization_type.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of base_field => f y) hab)))
  · change spec_map (algebraMap K base_field) ≫ Spec.map c ≫ j = P.point_morphism
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : AbelianVariety_2 K)
    (i : L →+* R)

noncomputable def laurent_subalgebra_base_change : AbelianVariety_2 L where
  X := (Over.pullback (spec_map j)).obj A.X
  grp := ((Over.pullback (spec_map j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (spec_map j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (spec_map j)))

theorem exists_add_equiv_base_change :
    ∃ u : integral_realization_type A (i.comp j) ≃+ integral_realization_type (laurent_subalgebra_base_change j A) i,
    ∀ P, (u P).point_morphism ≫ pullback.fst A.X.hom (spec_map j) = P.point_morphism := by
  have comp : spec_map (i.comp j) = spec_map i ≫ spec_map j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec_over_field_1 i ⟶ (Over.pullback (spec_map j)).obj (spec_over_field_1 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (spec_map i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : integral_realization_type A (i.comp j) →+ integral_realization_type (laurent_subalgebra_base_change j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (spec_map j)).map P.point_morphism_1)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (spec_map j)) P.point_morphism_1
        Q.point_morphism_1)).trans
        (MonObj.comp_mul (M := (laurent_subalgebra_base_change j A).X) ..)
  have fst (P) : (u P).point_morphism ≫ pullback.fst A.X.hom (spec_map j) = P.point_morphism := by
    change (pullback.lift (𝟙 _) (spec_map i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => integral_realization_type.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.point_morphism ≫ pullback.fst A.X.hom (spec_map j)) ?_),
      integral_realization_type.ext (pullback.hom_ext (fst _) ((Over.w (integral_realization_type.point_morphism_1 _)).trans
        (Over.w Q.point_morphism_1).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.point_morphism ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ spec_map j) (Over.w Q.point_morphism_1)).trans comp.symm

end

theorem torsion_encard {K : faltings_data} (A : AbelianVariety_2 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : faltings_model_data A | n • P = 0}.encard = (n ^ (2 * faltings_bound A) : ℕ) := by
  have e : {P : faltings_model_data A | n • P = 0}.ncard = n ^ (2 * faltings_bound A) :=
    (arithmetic_geometry_principle_1 K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem torsion_encard_1 {K : faltings_data} (A : AbelianVariety_2 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : faltings_model_data A, n • P = 0 → ∀ s : faltings_field_data K, s • P = P) :
    {P : integral_realization_type A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * faltings_bound A) : ℕ) := by
  let f : integral_realization_type A (RingHom.id K) →+ faltings_model_data A :=
    integral_realization_type.map_abelian_variety_points A (algebraMap K base_field) rfl
  have inj : Function.Injective f :=
    map_abelian_variety_points_injective ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K base_field) (algebraMap K base_field) rfl
  rw [← torsion_encard A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := extension_ring_criterion K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem number_field_algebra_condition : exists_abelian_variety_full_torsion := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := preimage_number_field_extension_condition g
  obtain ⟨Z, int_109⟩ := exists_finite_fixing_set (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (torsion_encard A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set base_field)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : faltings_data := K ⊔ adjoin ℚ (Z : Set base_field)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : faltings_model_data A ≃+ faltings_model_data (laurent_subalgebra_base_change j A), _ :=
    exists_add_equiv_base_change j A (algebraMap L base_field)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have sta_101 : faltings_bound (laurent_subalgebra_base_change j A) = faltings_bound A := by
    have e := torsion_encard (laurent_subalgebra_base_change j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        torsion_encard A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, laurent_subalgebra_base_change j A, sta_101,
    sta_101 ▸ torsion_encard_1 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : spec_map (s.1 : base_field →+* base_field) ≫ P.point_morphism = P.point_morphism :=
    congrArg variety_base_change.point_morphism
    (int_109 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine integral_realization_type.ext (pullback.hom_ext ?_ ((Over.w (integral_realization_type.point_morphism_1 _)).trans
    (Over.w (integral_realization_type.point_morphism_1 _)).symm))
  exact ((Category.assoc (spec_map (s.1 : base_field →+* base_field)) _ _).trans
    (congrArg (spec_map (s.1 : base_field →+* base_field) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry Limits

private theorem independent_germ_family_bound {F : Type} [Field F] (A : AbelianVariety_2 F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : faltings_bound A ≤ g := by
  unfold faltings_bound
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem faltings_bound_base_change_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : AbelianVariety_2 F) :
    faltings_bound (laurent_subalgebra_base_change φ.toRingHom A) = faltings_bound A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (spec_map φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (spec_map φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem encard_torsion_le_of_injective {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem torsion_encard_le_base_change {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (spec_map j)] (A : AbelianVariety_2 F) :
    {P : integral_realization_type A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : integral_realization_type (laurent_subalgebra_base_change j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := exists_add_equiv_base_change j A (RingHom.id K)
  refine le_trans (encard_torsion_le_of_injective
    (integral_realization_type.map_abelian_variety_points A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => integral_realization_type.ext ?_) (encard_torsion_le_of_injective u.toAddMonoidHom u.injective)
  have k : spec_map j ≫ P.point_morphism = spec_map j ≫ Q.point_morphism :=
    congrArg integral_realization_type.point_morphism e
  exact (cancel_epi _).1 k

private theorem torsion_encard_base_change_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : AbelianVariety_2 F) :
    {P : integral_realization_type A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : integral_realization_type (laurent_subalgebra_base_change φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact torsion_encard_le_base_change φ.toRingHom A

theorem field_degree_condition_1.galois_matrix_factorization_bound {g d t : ℕ} (h : field_degree_condition_1 g d t) (F : Type) [Field F]
    [NumberField F] (A : AbelianVariety_2 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : integral_realization_type A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : faltings_data, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] base_field).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] base_field)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (torsion_encard_base_change_equiv φ.toRingEquiv A).trans
    (h K _ hK ((faltings_bound_base_change_equiv φ.toRingEquiv A).trans_le (independent_germ_family_bound A hg))).1

end NumberFieldEmbeddings_1

end
