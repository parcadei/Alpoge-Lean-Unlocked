import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import P.ExistsPreimageOfAlgebraic_M84228

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : padic_galois_group}

theorem map_point_morphism {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : ProperIntegralVariety K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : variety_base_change A i) :
    (variety_base_change.map_abelian_variety_points A ψ h P).point_morphism = spec_map_2 ψ ≫ P.point_morphism := rfl

theorem map_abelian_variety_points_injective {K R R' : Type} [Field K] [Field R] [Field R'] (A : ProperIntegralVariety K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (variety_base_change.map_abelian_variety_points A ψ h) := by
  intro P Q e
  have : Flat (spec_map_2 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (spec_map_2 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (spec_map_2 ψ)
  exact variety_base_change.ext ((cancel_epi (spec_map_2 ψ)).mp (congrArg variety_base_change.point_morphism e))

theorem exists_point_base_change_preimage (h : card_nsmul_ker_eq_pow_twice_dim) {A : ProperIntegralVariety K} {σ : K →+* ℂ}
    {e : rational_alg_closure →+* ℂ}
    (he : e.comp (algebraMap K rational_alg_closure) = σ) {n : ℕ} (hn : n ≠ 0) {P : variety_base_change A σ}
      (hP : n • P = 0) :
    ∃ Q : weierstrass_representation_space A, variety_base_change.map_abelian_variety_points A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := weierstrass_representation_space A) n).ker →
    (nsmulAddMonoidHom (α := variety_base_change A σ) n).ker :=
    fun Q => ⟨variety_base_change.map_abelian_variety_points A e he Q.1, by
      show n • variety_base_change.map_abelian_variety_points A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A rational_alg_closure (algebraMap K rational_alg_closure) n hn
  have : Finite (nsmulAddMonoidHom (α := variety_base_change A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (map_abelian_variety_points_injective A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem nonempty_algebraic_closure_complex_hom : Nonempty (rational_alg_closure →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] ℂ)⟩

theorem mem_of_fixed_by_galois [NumberField K] {z : rational_alg_closure} (h : ∀ g : number_field_extension_data_1 K,
    g.1 z = z) : z ∈ K := by
  have := rational_algebraic_closure_galois K
  have h1 : z ∈ (⊥ : IntermediateField K rational_alg_closure) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem nonempty_alg_hom_of_fg {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_specialization_ne_zero {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    nonempty_alg_hom_of_fg (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have shifted_commutator_sandwich_eq_zero : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← shifted_commutator_sandwich_eq_zero, map_mul]
  exact mul_eq_zero_of_left e _

theorem constant_of_finite_specialization_range {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_specialization_ne_zero h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : padic_galois_group} {X : ProperIntegralVariety K}

theorem map_points_comp_1 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : variety_base_change X i) :
    variety_base_change.map_abelian_variety_points X ψ h' (variety_base_change.map_abelian_variety_points X φ h P) = variety_base_change.map_abelian_variety_points X χ h'' P := by
  apply variety_base_change.ext
  rw [map_point_morphism, map_point_morphism, map_point_morphism, ← Category.assoc,
    spec_map_comp_1, e]

theorem map_points_id {R : Type} [CommRing R] {i : K →+* R} (h) (P : variety_base_change X i) :
    variety_base_change.map_abelian_variety_points X (RingHom.id R) h P = P := by
  apply variety_base_change.ext
  rw [map_point_morphism]
  simp [spec_map_2]

theorem map_points_injective {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (variety_base_change.map_abelian_variety_points X φ h) := by
  intro P Q e
  have : IsDominant (spec_map_2 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact variety_base_change.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((point_morphism_comp_structure P).trans (point_morphism_comp_structure Q).symm) (spec_map_2 φ)
      (congrArg variety_base_change.point_morphism e))

variable {Ω : Type} [Field Ω] [Algebra rational_alg_closure Ω]

noncomputable abbrev padic_embedding (K : padic_galois_group) (R : Type) [CommRing R]
    [Algebra rational_alg_closure R] : K →+* R :=
  (algebraMap rational_alg_closure R).comp (algebraMap K rational_alg_closure)

theorem algebra_map_comp_embedding {R S : Type} [CommRing R] [CommRing S] [Algebra rational_alg_closure R]
    [Algebra rational_alg_closure S]
    (s : R →ₐ[rational_alg_closure] S) : (s : R →+* S).comp (padic_embedding K R) = padic_embedding K S :=
  RingHom.ext fun _ => s.commutes _

theorem base_change_point_evaluation (Q : variety_base_change X (padic_embedding K Ω)) :
    ∃ (S : Subalgebra rational_alg_closure Ω) (_ : S.FG) (Q' : variety_base_change X (padic_embedding K S)),
    variety_base_change.map_abelian_variety_points X (S.val : S →+* Ω) (algebra_map_comp_embedding _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[rational_alg_closure] rational_alg_closure =>
      variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s) Q').Finite →
      ∃ P : weierstrass_representation_space X, variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.point_morphism x))
  have hr : Set.range Q.point_morphism ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.point_morphism hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.point_morphism := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (padic_embedding K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact point_morphism_comp_structure Q
  have hab' : ∀ y : K, a (b y) = algebraMap rational_alg_closure Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin rational_alg_closure (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : variety_base_change X i, P.point_morphism = spec_map_2 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (spec_map_2 c ≫ j) ?_), rfl⟩
    change (spec_map_2 c ≫ j) ≫ X.X.hom = spec_map_2 i
    rw [Category.assoc, ← hb, ← hc, ← spec_map_comp_1]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := padic_embedding K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', variety_base_change.ext ?_, fun hf => ?_⟩
  · rw [map_point_morphism, hQ', ← Category.assoc, spec_map_comp_1, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[rational_alg_closure] rational_alg_closure,
      (variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s) Q').point_morphism =
        spec_map_2 ((s : S →+* rational_alg_closure).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [map_point_morphism, hQ', ← Category.assoc, spec_map_comp_1]
    have k : ∀ z, ∃ c, algebraMap rational_alg_closure S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine constant_of_finite_specialization_range ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[rational_alg_closure] rational_alg_closure =>
          variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s) Q')
        fun s : S →ₐ[rational_alg_closure] rational_alg_closure => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg variety_base_change.point_morphism h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of rational_alg_closure => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := nonempty_alg_hom_of_fg (S := S) ⟨_, rfl⟩
    refine ⟨variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s) Q',
      variety_base_change.ext ?_⟩
    rw [map_point_morphism]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, spec_map_comp_1, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap rational_alg_closure Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem exists_division_point_of_base_change {n : ℕ} {P : weierstrass_representation_space X}
    {Q : variety_base_change X (padic_embedding K Ω)}
    (h : n • Q = variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure Ω) rfl P) :
      ∃ Q₀ : weierstrass_representation_space X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := base_change_point_evaluation Q
  obtain ⟨s⟩ := nonempty_alg_hom_of_fg hS
  have k : n • Q' = variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure S) rfl P := by
    apply map_points_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (algebra_map_comp_embedding _)
    rw [map_nsmul, e, h, map_points_comp_1 _ _ _ _ (χ := algebraMap rational_alg_closure Ω) rfl]
  refine ⟨variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s) Q', ?_⟩
  have := congrArg (variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s)) k
  rw [map_nsmul] at this
  exact this.trans ((map_points_comp_1 _ (s : S →+* rational_alg_closure) _ _ (χ := RingHom.id rational_alg_closure)
    (RingHom.ext s.commutes)
    rfl P).trans (map_points_id _ P))

theorem finite_torsion_of_finite_kernel {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := weierstrass_representation_space X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := weierstrass_representation_space X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := variety_base_change X (padic_embedding K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (map_abelian_variety_points_injective X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := base_change_point_evaluation Q.1
    have k : n • Q' = 0 := by
      apply map_points_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (algebra_map_comp_embedding _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := weierstrass_representation_space X) n).ker : Set
      (weierstrass_representation_space X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (variety_base_change.map_abelian_variety_points X (s : S →+* rational_alg_closure) (algebra_map_comp_embedding s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, map_abelian_variety_points_injective X (algebraMap rational_alg_closure Ω) rfl ?_⟩, Subtype.ext hP⟩
    show variety_base_change.map_abelian_variety_points X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surjective_nsmul_of_lattice_quotient {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem nsmul_surjective_and_kernel_card (h₁ : exists_faltings_data) (h₂ : faltings_coordinate_condition) :
    nsmul_surjective_and_card_ker := by
  intro K X n hn
  obtain ⟨e⟩ := nonempty_algebraic_closure_complex_hom
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (padic_embedding K ℂ)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := surjective_nsmul_of_lattice_quotient hu.surj shifted_commutator_sandwich_eq_zero mul_106 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := variety_base_change X (padic_embedding K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (finite_torsion_of_finite_kernel ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure ℂ) rfl P)
    exact exists_division_point_of_base_change hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := variety_base_change X (padic_embedding K ℂ)) n).ker)
      (fun P => ⟨variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (map_abelian_variety_points_injective X _ rfl (congrArg Subtype.val e))
    show n • variety_base_change.map_abelian_variety_points X (algebraMap rational_alg_closure ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem field_property_of_nsmul_surjective (h : nsmul_surjective_and_card_ker) : card_nsmul_ker_eq_pow_twice_dim := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K rational_alg_closure := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : rational_alg_closure →+* Ω, e.comp (algebraMap K rational_alg_closure) = i := by
    let _ := i.toAlgebra
    let e : rational_alg_closure →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (finite_torsion_of_finite_kernel (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end ExplicitBounds_1.AbelianVariety_1

end
