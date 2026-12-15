import P.FieldDegreeCondition_M83720
import P.ExistsPreimageOfAlgebraic_M62269
import P.EncardGeOfShortVector_M94952
import P.ExistsFiniteFixingSetOfFinite_M96191

namespace NumberFieldEmbeddings_1

open Eff_100 IntermediateField CategoryTheory AlgebraicGeometry Limits

def exists_witt_lift_of_fixed : Prop := ∀ (K : Equ_100) (A : Abe_100 K) (P : TranslatedThresholdFamily A), (∀ s : compatible_group_actions K, s • P = P) →
  ∃ Q : WittCoordinateLift A (RingHom.id K), WittCoordinateLift.map A (algebraMap K Alg_100) rfl Q = P

def exists_abelian_variety_full_torsion : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : Equ_100) (_ : NumberField K) (A : Abe_100 K), dim A = g ∧
  {P : WittCoordinateLift A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def number_field_embedding_condition_4 : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ field_degree_condition_1 g d t

theorem extension_ring_criterion : exists_witt_lift_of_fixed := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of Alg_100)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.derivation_compatibility_of_realizations x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.derivation_compatibility_of_realizations (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.derivation_compatibility_of_realizations := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K Alg_100) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := int_106.mv_polynomial_differential_condition.mem_range_of_fixed_by_aut_1 K fun s => by
    have k : specMap_1 (s.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations := congrArg WittCoordinateLift.derivation_compatibility_of_realizations (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of Alg_100 => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), WittCoordinateLift.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of Alg_100 => f y) hab)))
  · change specMap_1 (algebraMap K Alg_100) ≫ Spec.map c ≫ j = P.derivation_compatibility_of_realizations
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : Abe_100 K) (i : L →+* R)

noncomputable def laurent_subalgebra_base_change : Abe_100 L where
  X := (Over.pullback (specMap_1 j)).obj A.X
  grp := ((Over.pullback (specMap_1 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specMap_1 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specMap_1 j)))

theorem exists_add_equiv_base_change : ∃ u : WittCoordinateLift A (i.comp j) ≃+ WittCoordinateLift (laurent_subalgebra_base_change j A) i,
    ∀ P, (u P).derivation_compatibility_of_realizations ≫ pullback.fst A.X.hom (specMap_1 j) = P.derivation_compatibility_of_realizations := by
  have comp : specMap_1 (i.comp j) = specMap_1 i ≫ specMap_1 j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (specMap_1 j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specMap_1 i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : WittCoordinateLift A (i.comp j) →+ WittCoordinateLift (laurent_subalgebra_base_change j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specMap_1 j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specMap_1 j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (laurent_subalgebra_base_change j A).X) ..)
  have fst (P) : (u P).derivation_compatibility_of_realizations ≫ pullback.fst A.X.hom (specMap_1 j) = P.derivation_compatibility_of_realizations := by
    change (pullback.lift (𝟙 _) (specMap_1 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => WittCoordinateLift.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.derivation_compatibility_of_realizations ≫ pullback.fst A.X.hom (specMap_1 j)) ?_),
      WittCoordinateLift.ext (pullback.hom_ext (fst _) ((Over.w (WittCoordinateLift.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.derivation_compatibility_of_realizations ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specMap_1 j) (Over.w Q.hom)).trans comp.symm

end

theorem torsion_encard {K : Equ_100} (A : Abe_100 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : TranslatedThresholdFamily A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : TranslatedThresholdFamily A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (is_dependent_over_set.encard_ge_of_short_vector K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem torsion_encard_1 {K : Equ_100} (A : Abe_100 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : TranslatedThresholdFamily A, n • P = 0 → ∀ s : compatible_group_actions K, s • P = P) :
    {P : WittCoordinateLift A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : WittCoordinateLift A (RingHom.id K) →+ TranslatedThresholdFamily A := WittCoordinateLift.map A (algebraMap K Alg_100) rfl
  have inj : Function.Injective f := PairedCoreHypotheses.point_map_injective ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K Alg_100) (algebraMap K Alg_100) rfl
  rw [← torsion_encard A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := extension_ring_criterion K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem number_field_algebra_condition : exists_abelian_variety_full_torsion := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := preimage_number_field_extension_condition g
  obtain ⟨Z, int_109⟩ := PairedCoreHypotheses.indexed_polynomial_row.exists_finite_fixing_set_of_finite (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (torsion_encard A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set Alg_100)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : Equ_100 := K ⊔ adjoin ℚ (Z : Set Alg_100)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : TranslatedThresholdFamily A ≃+ TranslatedThresholdFamily (laurent_subalgebra_base_change j A), _ := exists_add_equiv_base_change j A (algebraMap L Alg_100)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have sta_101 : dim (laurent_subalgebra_base_change j A) = dim A := by
    have e := torsion_encard (laurent_subalgebra_base_change j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, torsion_encard A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, laurent_subalgebra_base_change j A, sta_101, sta_101 ▸ torsion_encard_1 _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specMap_1 (s.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations := congrArg PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations
    (int_109 ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine WittCoordinateLift.ext (pullback.hom_ext ?_ ((Over.w (WittCoordinateLift.hom _)).trans (Over.w (WittCoordinateLift.hom _)).symm))
  exact ((Category.assoc (specMap_1 (s.1 : Alg_100 →+* Alg_100)) _ _).trans
    (congrArg (specMap_1 (s.1 : Alg_100 →+* Alg_100) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem intermediate_number_field_condition_16 : number_field_embedding_condition_4 := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := number_field_algebra_condition g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end NumberFieldEmbeddings_1
