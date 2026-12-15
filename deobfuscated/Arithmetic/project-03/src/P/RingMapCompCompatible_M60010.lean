import P.WittLiftCompStructureMap_M18501
import P.NsmulSurjectiveAndCardKer_M20880
import P.PointMapInjective_M26732

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry NumberField int_106
namespace PairedArithmeticSchemes

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem exists_linear_retraction {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_specialization_ne_zero_1 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := exists_linear_retraction (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have shifted_commutator_sandwich_eq_zero : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← shifted_commutator_sandwich_eq_zero, map_mul]
  exact mul_eq_zero_of_left e _

theorem diagonal_mem_generated_subring {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_specialization_ne_zero_1 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : Equ_100} {X : Abe_100 K}

theorem ring_map_comp_compatible {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : WittCoordinateLift X i) :
    WittCoordinateLift.map X ψ h' (WittCoordinateLift.map X φ h P) = WittCoordinateLift.map X χ h'' P := by
  apply WittCoordinateLift.ext
  rw [spectrum_derivation_naturality, spectrum_derivation_naturality, spectrum_derivation_naturality, ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, e]

theorem witt_lift_map_id {R : Type} [CommRing R] {i : K →+* R} (h) (P : WittCoordinateLift X i) :
    WittCoordinateLift.map X (RingHom.id R) h P = P := by
  apply WittCoordinateLift.ext
  rw [spectrum_derivation_naturality]
  simp [specMap_1]

theorem tensor_map_left_injective {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (WittCoordinateLift.map X φ h) := by
  intro P Q e
  have : IsDominant (specMap_1 φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact WittCoordinateLift.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((exists_dvd_of_box_dimension.witt_lift_comp_structure_map P).trans (exists_dvd_of_box_dimension.witt_lift_comp_structure_map Q).symm) (specMap_1 φ) (congrArg WittCoordinateLift.derivation_compatibility_of_realizations e))

variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

noncomputable abbrev exists_basis_with_residue_control (K : Equ_100) (R : Type) [CommRing R] [Algebra Alg_100 R] : K →+* R :=
  (algebraMap Alg_100 R).comp (algebraMap K Alg_100)

theorem residue_basis_map_comp {R S : Type} [CommRing R] [CommRing S] [Algebra Alg_100 R] [Algebra Alg_100 S]
    (s : R →ₐ[Alg_100] S) : (s : R →+* S).comp (exists_basis_with_residue_control K R) = exists_basis_with_residue_control K S :=
  RingHom.ext fun _ => s.commutes _

theorem eventually_transfer_to_alg_closed_fields (Q : WittCoordinateLift X (exists_basis_with_residue_control K Ω)) : ∃ (S : Subalgebra Alg_100 Ω) (_ : S.FG) (Q' : WittCoordinateLift X (exists_basis_with_residue_control K S)),
    WittCoordinateLift.map X (S.val : S →+* Ω) (residue_basis_map_comp _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[Alg_100] Alg_100 => WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s) Q').Finite →
      ∃ P : TranslatedThresholdFamily X, WittCoordinateLift.map X (algebraMap Alg_100 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.derivation_compatibility_of_realizations x))
  have hr : Set.range Q.derivation_compatibility_of_realizations ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.derivation_compatibility_of_realizations hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.derivation_compatibility_of_realizations := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (exists_basis_with_residue_control K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact exists_dvd_of_box_dimension.witt_lift_comp_structure_map Q
  have hab' : ∀ y : K, a (b y) = algebraMap Alg_100 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin Alg_100 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : WittCoordinateLift X i, P.derivation_compatibility_of_realizations = specMap_1 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMap_1 c ≫ j) ?_), rfl⟩
    change (specMap_1 c ≫ j) ≫ X.X.hom = specMap_1 i
    rw [Category.assoc, ← hb, ← hc, ← exists_dvd_of_box_dimension.spec_map_comp_2]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := exists_basis_with_residue_control K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', WittCoordinateLift.ext ?_, fun hf => ?_⟩
  · rw [spectrum_derivation_naturality, hQ', ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[Alg_100] Alg_100, (WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s) Q').derivation_compatibility_of_realizations =
        specMap_1 ((s : S →+* Alg_100).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [spectrum_derivation_naturality, hQ', ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2]
    have k : ∀ z, ∃ c, algebraMap Alg_100 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine diagonal_mem_generated_subring ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[Alg_100] Alg_100 => WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s) Q')
        fun s : S →ₐ[Alg_100] Alg_100 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg WittCoordinateLift.derivation_compatibility_of_realizations h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of Alg_100 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := exists_linear_retraction (S := S) ⟨_, rfl⟩
    refine ⟨WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s) Q', WittCoordinateLift.ext ?_⟩
    rw [spectrum_derivation_naturality]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap Alg_100 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem ten_variable_degree_induction {n : ℕ} {P : TranslatedThresholdFamily X} {Q : WittCoordinateLift X (exists_basis_with_residue_control K Ω)}
    (h : n • Q = WittCoordinateLift.map X (algebraMap Alg_100 Ω) rfl P) : ∃ Q₀ : TranslatedThresholdFamily X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := eventually_transfer_to_alg_closed_fields Q
  obtain ⟨s⟩ := exists_linear_retraction hS
  have k : n • Q' = WittCoordinateLift.map X (algebraMap Alg_100 S) rfl P := by
    apply tensor_map_left_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective (residue_basis_map_comp _)
    rw [map_nsmul, e, h, ring_map_comp_compatible _ _ _ _ (χ := algebraMap Alg_100 Ω) rfl]
  refine ⟨WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s) Q', ?_⟩
  have := congrArg (WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s)) k
  rw [map_nsmul] at this
  exact this.trans ((ring_map_comp_compatible _ (s : S →+* Alg_100) _ _ (χ := RingHom.id Alg_100) (RingHom.ext s.commutes)
    rfl P).trans (witt_lift_map_id _ P))

theorem eq_of_coefficient_map_eq {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := TranslatedThresholdFamily X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := TranslatedThresholdFamily X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := WittCoordinateLift X (exists_basis_with_residue_control K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨WittCoordinateLift.map X (algebraMap Alg_100 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (point_map_injective X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • WittCoordinateLift.map X (algebraMap Alg_100 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := eventually_transfer_to_alg_closed_fields Q.1
    have k : n • Q' = 0 := by
      apply tensor_map_left_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective (residue_basis_map_comp _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := TranslatedThresholdFamily X) n).ker : Set (TranslatedThresholdFamily X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (WittCoordinateLift.map X (s : S →+* Alg_100) (residue_basis_map_comp s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, point_map_injective X (algebraMap Alg_100 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show WittCoordinateLift.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem nsmul_surjective_of_kernel_spans {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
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

end PairedArithmeticSchemes

theorem natural_bound_of_dedekind_and_topology (h₁ : local_section_number_field_place_condition) (h₂ : local_section_dedekind_factorization_condition) : nsmul_surjective_and_card_ker_1 := by
  intro K X n hn
  obtain ⟨e⟩ := exists_embedding_of_subset
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (PairedArithmeticSchemes.exists_basis_with_residue_control K ℂ)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := PairedArithmeticSchemes.nsmul_surjective_of_kernel_spans hu.surj shifted_commutator_sandwich_eq_zero mul_106 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := WittCoordinateLift X (PairedArithmeticSchemes.exists_basis_with_residue_control K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (PairedArithmeticSchemes.eq_of_coefficient_map_eq ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (WittCoordinateLift.map X (algebraMap Alg_100 ℂ) rfl P)
    exact PairedArithmeticSchemes.ten_variable_degree_induction hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := WittCoordinateLift X (PairedArithmeticSchemes.exists_basis_with_residue_control K ℂ)) n).ker)
      (fun P => ⟨WittCoordinateLift.map X (algebraMap Alg_100 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (point_map_injective X _ rfl (congrArg Subtype.val e))
    show n • WittCoordinateLift.map X (algebraMap Alg_100 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem field_condition_of_nat_condition (h : nsmul_surjective_and_card_ker_1) : card_nsmul_ker_eq_pow_twice_dim := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Alg_100 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* Ω, e.comp (algebraMap K Alg_100) = i := by
    let _ := i.toAlgebra
    let e : Alg_100 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (PairedArithmeticSchemes.eq_of_coefficient_map_eq (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end PairedCoreHypotheses
