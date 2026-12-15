import Mathlib.AlgebraicGeometry.SpreadingOut
import P.RingHomCompCompatibility_M91464
import P.IntegralExtensionMap_M04867

section

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure} {g : ℕ}

abbrev complex_realization_1 (A : ProperIntegralVariety K) (e : rational_alg_closure →+* ℂ) :=
  variety_base_change A (e.comp (algebraMap K rational_alg_closure))

abbrev complex_realization_endomorphism (A : ProperIntegralVariety K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    complex_realization_1 A e →+ complex_realization_1 A e :=
  variety_base_change.map_abelian_variety_points A (σ : ℂ →+* ℂ) (aut_comp_base_embedding h)

structure VarietyPeriodMap (A : ProperIntegralVariety K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : period_coordinate_space (Fin g) →+ complex_realization_1 A e) : Prop where
  dim : variety_complexity A = g
  sg : is_period_matrix Ω
  ker : j.ker ≤ period_lattice_1 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ period_lattice_1 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    AbelianExponentialMap t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ period_vector Ω a)

structure TorsionUniformization (A : ProperIntegralVariety K) (X : AlgebraicThetaData M e ε (Fin g))
    (π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ prime_matrix_lattice _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ prime_matrix_lattice _, π (m • l) = 0
  exists_theta_mem_mul_with_smul_identity : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  exists_independent_descent : ∀ (γ : number_field_extension_data_1 M) (σ : number_field_extension_data_1 K), σ.1 = γ.1 → ∀ a a' : matrix_parameter_space (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  ana_103 : ∃ j, VarietyPeriodMap A X.Ω j ∧ ∀ a, variety_base_change.map_abelian_variety_points A e rfl (π a) = j (geometric_differential a)

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev proper_model (A : AbelianVariety_2 K) : ProperIntegralVariety K := ⟨A.X, A.grp, A.proper, A.integral⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}

theorem torsion_uniformization_is_torsion (h : TorsionUniformization A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := exists_nonzero_smul_mem_matrix_set a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

end

section

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}
section
open Limits MonObj

private theorem exists_spec_map_factorization_3 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = spec_map_2 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [spec_map_2, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem ring_hom_eq_of_spec_eq {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : spec_map_2 a = spec_map_2 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem spec_map_field_epi_1 {L : Type} [Field L] (i : L →+* ℂ) : Epi (spec_map_2 i) := by
  have : Flat (spec_map_2 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (spec_map_2 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem exists_descent_of_invariant_point {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → spec_map_2 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, spec_map_2 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := exists_spec_map_factorization_3 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using exists_frobenius_pow_mem_of_fixed 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, spec_map_comp_1] at this
      exact RingHom.congr_fun (ring_hom_eq_of_spec_eq this) r
  refine ⟨spec_map_2 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, spec_map_comp_1]
  exact congrArg (spec_map_2 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem exists_function_field_specialization {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of rational_alg_closure))
    [LocallyOfFiniteType t]
    (e : rational_alg_closure →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (spec_map_2 i ≫ W.fromSpecStalk _) ≫ t = spec_map_2 e ∧
        IsDominant (spec_map_2 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, spec_map_2 (σ : ℂ →+* ℂ) ≫ spec_map_2 i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_rational_alg_closure
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of rational_alg_closure), ⊤) :=
      (Scheme.ΓSpecIso (.of rational_alg_closure)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of rational_alg_closure), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_compatible_closed_embeddings e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have ist_101 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((ist_101 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact spec_map_comp_1 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := exists_aut_mapping_embeddings (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, spec_map_comp_1, ← hb]
    exact congrArg (spec_map_2 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem dominant_descent_compatibility {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (map_zeta_ratio_inv_action : ∀ i, ζ i ≫ C.f i = ξ) (determinant_product_equations_of_fintype : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have admissible_polynomial_family_estimate := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (map_zeta_ratio_inv_action P).trans (map_zeta_ratio_inv_action P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, map_zeta_ratio_inv_action]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, determinant_product_equations_of_fintype, determinant_product_equations_of_fintype]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% admissible_polynomial_family_estimate P, w], admissible_polynomial_family_estimate⟩

def geometric_point_morphism {T : Scheme.{0}} (t : T ⟶ Spec (.of rational_alg_closure)) (P : weierstrass_representation_space A) :
    Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec_over_field (algebraMap K rational_alg_closure)) ≫ P.point_morphism_1

private theorem spec_map_over_compatibility {T : Scheme.{0}} {t : T ⟶ Spec (.of rational_alg_closure)} {R : Type}
    [CommRing R] {c : rational_alg_closure →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = spec_map_2 c) {a}
      (ha : c.comp (algebraMap K rational_alg_closure) = a)
    (x : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X) {Q : variety_base_change A a}
      (h : s ≫ x.left = Q.point_morphism)
    (P : weierstrass_representation_space A) :
      s ≫ (x * geometric_point_morphism t P).left = (Q + variety_base_change.map_abelian_variety_points A c ha P).point_morphism := by
  have := MonObj.comp_mul (spec_base_change_map t ha s hs) x (geometric_point_morphism t P)
  rw [show spec_base_change_map t ha s hs ≫ x = Q.point_morphism_1 from Over.OverMorphism.ext h,
    show spec_base_change_map t ha s hs ≫ geometric_point_morphism t P = (variety_base_change.map_abelian_variety_points A c ha P).point_morphism_1
      from Over.OverMorphism.ext
      ((Category.assoc s t P.point_morphism).symm.trans (congrArg (· ≫ P.point_morphism) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem map_abelian_points_id (P : weierstrass_representation_space A) :
    variety_base_change.map_abelian_variety_points A (RingHom.id rational_alg_closure) (algebra_map_restrict K) P = P :=
  variety_base_change.ext ((congrArg (· ≫ P.point_morphism) (spec_map_id_2 rational_alg_closure)).trans
    (Category.id_comp _))

def integer_matrix_action (P : weierstrass_representation_space A) : underlying_scheme A ⟶ underlying_scheme A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * geometric_point_morphism
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem integer_matrix_action_snd (P : weierstrass_representation_space A) :
    integer_matrix_action P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem lift_relations_add_map {R : Type} [CommRing R] {c : rational_alg_closure →+* R} {a}
    (ha : c.comp (algebraMap K rational_alg_closure) = a) (Q : variety_base_change A a) (P : weierstrass_representation_space A) :
    lift_of_relations c ha Q ≫ integer_matrix_action P = lift_of_relations c ha (Q + variety_base_change.map_abelian_variety_points A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, integer_matrix_action, pullback.lift_fst, lift_of_relations_fst]
      exact spec_map_over_compatibility (lift_of_relations_snd _ _ _) ha _ (lift_of_relations_fst _ _ _) P)
  (by rw [Category.assoc, integer_matrix_action_snd, lift_of_relations_snd, lift_of_relations_snd])

private theorem integer_matrix_action_comp_eq_id {P Q : weierstrass_representation_space A} (h : P + Q = 0) :
    integer_matrix_action P ≫ integer_matrix_action Q = 𝟙 _ := pullback.hom_ext
  (hom_ext_of_pointwise_eq (by
    simp only [Category.assoc, pullback.condition, integer_matrix_action_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, lift_relations_add_map_assoc, lift_relations_add_map_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, integer_matrix_action_snd, integer_matrix_action_snd, Category.id_comp])

instance (P : weierstrass_representation_space A) : IsIso (integer_matrix_action P) :=
  ⟨integer_matrix_action (-P), integer_matrix_action_comp_eq_id (add_neg_cancel P),
    integer_matrix_action_comp_eq_id (neg_add_cancel P)⟩

private theorem exists_lift_of_relations {R : Type} [CommRing R] {c : rational_alg_closure →+* R} {a}
    (ha : c.comp (algebraMap K rational_alg_closure) = a)
    {s : Spec (.of R) ⟶ underlying_scheme A} (hs : s ≫ pullback.snd _ _ = spec_map_2 c) :
      ∃ Q, s = lift_of_relations c ha Q :=
  ⟨point_of_spec_morphism (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, spec_map_comp_1, ha]),
    pullback.hom_ext (by rw [lift_of_relations_fst]; rfl) (by rw [lift_of_relations_snd, hs])⟩

theorem exists_compatible_variety_representation (f : complex_realization_1 A e →+ complex_realization_1 B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (complex_realization_endomorphism A (fun z _ => k z) Q) = complex_realization_endomorphism B (fun z _ => k z) (f Q)) :
    ∃ φ : weierstrass_representation_space A →+ weierstrass_representation_space B, variety_map_condition φ ∧ ∀ P,
      variety_base_change.map_abelian_variety_points B e rfl (φ P) = f (variety_base_change.map_abelian_variety_points A e rfl P) := by
  have := spec_map_field_epi_1 e
  choose φ hφ using fun P : weierstrass_representation_space A => show ∃ R,
    variety_base_change.map_abelian_variety_points B e rfl R = f (variety_base_change.map_abelian_variety_points A e rfl P) by
    obtain ⟨y, hy⟩ :=
      exists_descent_of_invariant_point e (f (variety_base_change.map_abelian_variety_points A e rfl P)).point_morphism fun σ
      k => congrArg variety_base_change.point_morphism
      ((h σ k _).symm.trans (congrArg f (ring_hom_comp_compatibility (RingHom.ext k) _ _ rfl P)))
    exact ⟨point_of_spec_morphism y (by
      rw [← cancel_epi (spec_map_2 e), reassoc_of% hy, point_morphism_comp_structure,
        spec_map_comp_1]),
      variety_base_change.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => map_abelian_variety_points_injective B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, ist_101, ite_101, ite_102⟩ := exists_function_field_specialization (pullback.snd _ _ : underlying_scheme A ⟶ _) e
  obtain ⟨Q, hQ⟩ := exists_lift_of_relations rfl ist_101
  have mv : ∀ (σ : RingAut ℂ) R,
    spec_map_2 (σ : ℂ →+* ℂ) ≫ lift_of_relations e rfl Q = lift_of_relations e rfl R →
      spec_map_2 (σ : ℂ →+* ℂ) ≫ (f Q).point_morphism = (f R).point_morphism := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, lift_of_relations_snd, lift_of_relations_fst, spec_map_comp_1] at k k'
    exact congrArg variety_base_change.point_morphism
      ((h σ (RingHom.congr_fun (ring_hom_eq_of_spec_eq k)) Q).symm.trans
      (congrArg f (variety_base_change.ext k')))
  obtain ⟨y, hy⟩ := exists_descent_of_invariant_point i (f Q).point_morphism fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, spec_map_comp_1, RingHom.ext (f := RingHom.comp _ i) k])
  have := spec_map_field_epi_1 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : underlying_scheme A ⟶ _) ≫ spec_map_2 (algebraMap F rational_alg_closure)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (spec_map_2 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, point_morphism_comp_structure, ← spec_map_comp_1, ← ist_101, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, power_growth_estimate_of_le_pow⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = lift_of_relations e rfl Q ∧
    ξ ≫ ρ = (f Q).point_morphism :=
    ⟨spec_map_2 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at ite_101 ite_102
  let t := U.ι ≫ (pullback.snd _ _ : underlying_scheme A ⟶ _)
  let r : Over.mk (t ≫ spec_map_2 (algebraMap F rational_alg_closure)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (underlying_scheme A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : underlying_scheme A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = spec_map_2 (RingHom.id rational_alg_closure) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (spec_map_id_2 rational_alg_closure).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    exists_lift_of_relations (algebra_map_restrict K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ integer_matrix_action (P - P₀) = lift_of_relations _ (algebra_map_restrict K) P :=
    fun P => by
    rw [reassoc_of% h₀, lift_relations_add_map, map_abelian_points_id, add_sub_cancel]
  let R₀ : weierstrass_representation_space B := base_change_point (spec_base_change_map t (algebra_map_restrict F) s hs ≫ r)
  let C : (underlying_scheme A).OpenCover := Scheme.Cover.mkOfCovers (weierstrass_representation_space A) (fun _ => U)
    (fun P => U.ι ≫ integer_matrix_action (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ integer_matrix_action (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := exists_lift_of_relations (algebra_map_restrict K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : underlying_scheme A ⟶ _) z determinant_product_equations_of_fintype).trans
          (spec_map_id_2 rational_alg_closure).symm)
      refine map_zeta_ratio_inv_action (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint rational_alg_closure), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun P : weierstrass_representation_space A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ integer_matrix_action (P - P₀) = lift_of_relations e rfl Q ∧ ζ ≫ (r * geometric_point_morphism t (φ P - R₀)).left =
        (f Q + f (variety_base_change.map_abelian_variety_points A e rfl P₀) - variety_base_change.map_abelian_variety_points B e rfl R₀).point_morphism by
    obtain ⟨σ, hσ⟩ := ite_102 (lift_of_relations e rfl Q ≫ integer_matrix_action (P₀ - P)) inferInstance
    refine ⟨spec_map_2 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, integer_matrix_action_comp_eq_id (by
        abel), Category.comp_id], ?_⟩
    rw [lift_relations_add_map] at hσ
    refine (spec_map_over_compatibility (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, lift_of_relations_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ power_growth_estimate_of_le_pow).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    dominant_descent_compatibility C (fun P => (r * geometric_point_morphism t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ spec_map_2 (algebraMap F rational_alg_closure)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ integer_matrix_action _) ≫ _
      rw [Category.assoc, Category.assoc, integer_matrix_action_snd_assoc])) ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  refine ⟨G, g1, fun P q bracket_quadratic_form_le definable_formula_exists_arrays => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ integer_matrix_action (P - P₀) := (pullback.hom_ext (by rw [bracket_quadratic_form_le, lift_of_relations_fst])
    (by rw [definable_formula_exists_arrays, lift_of_relations_snd, spec_map_id_2])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (spec_map_over_compatibility hs (algebra_map_restrict F) r
    (Q := R₀) rfl _).symm
  rw [map_abelian_points_id, add_sub_cancel]
  rfl

end

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}

theorem variety_map_eq_zero_of_torsion_vanishing {φ : weierstrass_representation_space A →+ weierstrass_representation_space B}
    (k : variety_map_condition φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  let e : rational_alg_closure →+* ℂ := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := nonempty_local_expansion_coordinates K A
  obtain ⟨b⟩ := nonempty_local_expansion_coordinates F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K rational_alg_closure))
  obtain ⟨v, wed_100⟩ := b.exp (e.comp (algebraMap F rational_alg_closure))
  obtain ⟨J, blo_104⟩ := exists_equivariant_algebraic_lift k a b
  replace blo_104 := blo_104 e _ _ rfl rfl u v hu wed_100
  have d := (topological_submodule_condition _ _ _ _ _ _ wed_100).1
  have l := projective_cover_linear_compatibility (topological_submodule_condition _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        exists_point_base_change_preimage
        (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl m₀.ne' q
      rw [mulVecLin_apply, ← blo_104, ← hP, map_points_base_change, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, map_abelian_variety_points_injective A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => map_abelian_variety_points_injective B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (variety_base_change.map_abelian_variety_points A e rfl P)
  rw [← map_points_base_change k rfl rfl, ← hx, blo_104, ← mulVecLin_apply, l]
  simp

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

end
