import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace ResidueFieldSpecialization

variable {k : Type} [Field k]

lemma spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap_1 ψ ≫ specMap_1 φ = specMap_1 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap_1, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

def precomp_monoid_hom {X Y M : Over (Spec (.of k))} [MonObj M] (f : X ⟶ Y) : (Y ⟶ M) →* (X ⟶ M) where
  toFun g := f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := MonObj.comp_mul f

lemma presentation_support_restriction {K K' : Type} [Field K] [Field K'] (g : CommRingCat.of K ⟶ CommRingCat.of K')
    {X : Scheme.{0}} (u v : Spec (.of K) ⟶ X) (h : Spec.map g ≫ u = Spec.map g ≫ v) : u = v := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective u
  obtain ⟨⟨x', ψ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective v
  simp only [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp] at h ⊢
  have h' : (⟨x, φ ≫ g⟩ : Σ x, X.residueField x ⟶ CommRingCat.of K') = ⟨x', ψ ≫ g⟩ :=
    (X.SpecToEquivOfField K').symm.injective (by simpa using h)
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h'
  dsimp only at e he
  subst e
  have : φ = ψ := by
    ext t
    apply g.hom.injective
    simpa using congr_arg (fun q => q.hom t) he
  rw [this]

lemma exists_s_integer_to_valuation_subring {K K' : Type} [Field K] [Field K'] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsPreimmersion j]
    (a : Spec (.of K) ⟶ X) (g : CommRingCat.of K ⟶ CommRingCat.of K') (h : Spec (.of K') ⟶ Y)
    (hh : Spec.map g ≫ a = h ≫ j) : ∃ b : Spec (.of K) ⟶ Y, b ≫ j = a := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hh ⊢
  obtain ⟨p⟩ : Nonempty (Spec (.of K')) := ⟨IsLocalRing.closedPoint K'⟩
  have hx : ∃ y, j y = x := ⟨h p, by
    have := congr_arg (fun f => f p) hh
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
    exact this.symm⟩
  obtain ⟨y, rfl⟩ := hx
  have hs : Surjective (j.residueFieldMap y) := by
    intro z
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨t, rfl⟩ := j.stalkMap_surjective y s
    exact ⟨X.residue _ t, congr_arg (fun q => q.hom t) (Scheme.residue_residueFieldMap j y)⟩
  have : IsIso (j.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap y).hom.injective, hs⟩
  refine ⟨Spec.map (inv (j.residueFieldMap y) ≫ φ) ≫ Y.fromSpecResidueField y, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]

def finite_base_intermediate_field (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (m : ℕ) :
    IntermediateField k Ω :=
  { ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω).eqLocusField (RingHom.id Ω) with
    algebraMap_mem' := fun c => (FiniteField.frobeniusAlgHom k Ω ^ m).commutes c }

lemma mem_frobenius_fixed_field_iff {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ} {x : Ω} :
    x ∈ finite_base_intermediate_field k Ω m ↔ x ^ (Fintype.card k ^ m) = x := by
  change (FiniteField.frobeniusAlgHom k Ω ^ m) x = x ↔ _
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma mem_valuation_subring_of_pow_eq_self {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {N : ℕ} (hN : 2 ≤ N) {x : Ω}
    (hx : x ^ N = x) : x ∈ O := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  by_cases h0 : x = 0
  · rw [h0]; exact O.zero_mem
  have h1 : x * x ^ n = 1 := by
    apply mul_right_cancel₀ h0
    rw [← _root_.pow_succ', _root_.one_mul, ← _root_.pow_succ, hx]
  have h2 : x = x⁻¹ ^ n := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h1
  rw [h2]
  exact O.pow_mem h n

lemma algebraic_of_frobenius_fixed {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (hm : 0 < m) {x : Ω} (hx : x ^ (Fintype.card k ^ m) = x) : IsAlgebraic k x :=
  ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Fintype.one_lt_card, by simp [hx]⟩

def exists_algebraically_closed_lift {k R Ω : Type} [Field k] [CommRing R] [Field Ω] [Algebra k R] [Algebra k Ω]
    (O : ValuationSubring Ω) [Algebra k O] (hk : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c)
    (f : R →ₐ[k] Ω) (hf : ∀ y, f y ∈ O) : R →ₐ[k] O :=
  { f.toRingHom.codRestrict O hf with
    commutes' := fun c => Subtype.ext ((f.commutes c).trans (hk c).symm) }

end ResidueFieldSpecialization

theorem base_condition_holds : index_block_hypothesis_1 := by
  intro h_le_8207 k Ω _ _ _ _ B O hO
  let : Algebra k O := ((algebraMap k Ω).codRestrict O hO).toAlgebra
  have h_loc_6529 : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c := fun _ => rfl
  have : IsScalarTower k O Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  let incl : O →ₐ[k] Ω := IsScalarTower.toAlgHom k O Ω
  let res : O →ₐ[k] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun _ => rfl }
  have hres : ∀ a b : O, res a = res b → (a : Ω) - b ∈ O.nonunits := fun a b h =>
    O.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, Ideal.Quotient.eq.mp h⟩
  have hb := h_le_8207 k O Ω B.toOver B.proper
  let E : (spec k O ⟶ B.toOver) ≃* (spec k Ω ⟶ B.toOver) :=
    MulEquiv.ofBijective (ResidueFieldSpecialization.precomp_monoid_hom (specMap_1 incl)) hb
  let ρ := (ResidueFieldSpecialization.precomp_monoid_hom (specMap_1 res)).comp E.symm.toMonoidHom
  have hρ : ∀ P, ρ P = specMap_1 res ≫ E.symm P := fun _ => rfl
  have hE : ∀ P Q, E.symm P = Q ↔ P = specMap_1 incl ≫ Q := fun P Q => E.symm_apply_eq
  refine ⟨ρ.ker, ?_, ?_⟩
  · intro σ τ Q hc
    have hQ : Q = specMap_1 incl ≫ E.symm Q := (hE Q _).mp rfl
    have key : ∀ (σ' : Ω →ₐ[k] Ω) (h : ∀ y : O, σ'.comp incl y ∈ O),
        ρ (specMap_1 σ' ≫ Q) = specMap_1 (res.comp (ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 (σ'.comp incl) h)) ≫
          E.symm Q := by
      intro σ' h
      have h0 : σ'.comp incl = incl.comp (ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 (σ'.comp incl) h) :=
        AlgHom.ext fun _ => rfl
      have h1 : E.symm (specMap_1 σ' ≫ Q) =
          specMap_1 (ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 (σ'.comp incl) h) ≫ E.symm Q := by
        rw [hE]
        conv_lhs => rw [hQ]
        rw [← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2, ← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2]
        exact congr_arg (fun a => specMap_1 a ≫ E.symm Q) h0
      rw [hρ, h1, ← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2]
    have h2 : res.comp (ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 (σ.comp incl) fun y => (hc y y.2).1) =
        res.comp (ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 (τ.comp incl) fun y => (hc y y.2).2.1) := by
      ext y
      apply Ideal.Quotient.eq.mpr
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hc y y.2).2.2
      exact hm
    rw [MonoidHom.mem_ker, map_div, key σ (fun y => (hc y y.2).1), key τ (fun y => (hc y y.2).2.1),
      h2, div_self']
  · intro m c hm hc
    have hq : 2 ≤ Fintype.card k ^ m :=
      (Fintype.one_lt_card (α := k)).trans_le (Nat.le_self_pow (by omega) _)
    let L := ResidueFieldSpecialization.finite_base_intermediate_field k Ω m
    have h_loc_20689 : ∀ x : L, algebraMap L Ω x ∈ O := fun x =>
      ResidueFieldSpecialization.mem_valuation_subring_of_pow_eq_self O hq (ResidueFieldSpecialization.mem_frobenius_fixed_field_iff.mp x.2)
    let h_loc_21393 : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
    let minimal_polynomial_matrix_identity : L →ₐ[k] O := ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 h_loc_21393 h_loc_20689
    obtain ⟨⟨x, φ⟩, hx⟩ := (B.toOver.left.SpecToEquivOfField Ω).symm.surjective c.left
    simp only [Scheme.SpecToEquivOfField_symm_apply] at hx
    have hφ : ∀ t, φ t ∈ L := by
      have h1 : (Spec.map (CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)) ≫ Spec.map φ) ≫
            B.toOver.left.fromSpecResidueField x =
          Spec.map φ ≫ B.toOver.left.fromSpecResidueField x := by
        rw [Category.assoc, hx]
        exact congr_arg (fun f => f.left) hc
      rw [← Spec.map_comp] at h1
      have h2 : (⟨x, φ ≫ CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)⟩ :
            Σ x, B.toOver.left.residueField x ⟶ CommRingCat.of Ω) = ⟨x, φ⟩ :=
        (B.toOver.left.SpecToEquivOfField Ω).symm.injective h1
      obtain ⟨_, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h2
      intro t
      have h3 := congr_arg (fun q => q.hom t) he
      simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
      exact h3
    let h_loc_21634 : B.toOver.left.residueField x ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (φ.hom.codRestrict L hφ)
    have h_loc_8339 : h_loc_21634 ≫ CommRingCat.ofHom h_loc_21393.toRingHom = φ := by ext t; rfl
    let h_loc_20054 : Spec (.of L) ⟶ B.toOver.left := Spec.map h_loc_21634 ≫ B.toOver.left.fromSpecResidueField x
    have h_loc_15926 : Spec.map (CommRingCat.ofHom h_loc_21393.toRingHom) ≫ h_loc_20054 = c.left := by
      rw [← hx, ← Category.assoc, ← Spec.map_comp, h_loc_8339]
    have over_object : h_loc_20054 ≫ B.toOver.hom = (spec k L).hom := by
      apply ResidueFieldSpecialization.presentation_support_restriction (CommRingCat.ofHom h_loc_21393.toRingHom)
      rw [← Category.assoc, h_loc_15926, Over.w c]
      change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom
        h_loc_21393.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
      rw [← Spec.map_comp]
      rfl
    let extension_set_of_finset : spec k L ⟶ B.toOver := Over.homMk h_loc_20054 over_object
    have extension_size_le : specMap_1 h_loc_21393 ≫ extension_set_of_finset = c := Over.OverMorphism.ext h_loc_15926
    have hlo_107 : E.symm c = specMap_1 minimal_polynomial_matrix_identity ≫ extension_set_of_finset := by
      rw [hE]
      conv_lhs => rw [← extension_size_le]
      rw [← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2]
      rfl
    have h_loc_19504 : ρ c = specMap_1 (res.comp minimal_polynomial_matrix_identity) ≫ extension_set_of_finset := by
      rw [hρ, hlo_107, ← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2]
    refine ⟨fun hle_103 => ?_, fun R _ _ j f hj hf hN => ?_⟩
    · rw [MonoidHom.mem_ker, h_loc_19504] at hle_103
      have h1 : extension_set_of_finset = 1 := by
        apply Over.OverMorphism.ext
        apply ResidueFieldSpecialization.presentation_support_restriction (CommRingCat.ofHom (res.comp minimal_polynomial_matrix_identity).toRingHom)
        exact congr_arg (fun f => f.left) (hle_103.trans (MonObj.comp_one (specMap_1 (res.comp minimal_polynomial_matrix_identity))).symm)
      rw [← extension_size_le, h1, MonObj.comp_one]
    · have hj' : IsPreimmersion j.left := hj.toIsPreimmersion
      let reindex_cast_complex : R →ₐ[k] O := ResidueFieldSpecialization.exists_algebraically_closed_lift O h_loc_6529 f hf
      have h_loc_5202 : E.symm (specMap_1 f ≫ j) = specMap_1 reindex_cast_complex ≫ j := by
        rw [hE, ← Category.assoc, ResidueFieldSpecialization.spec_map_comp_2]
        rfl
      rw [MonoidHom.mem_ker, map_div, div_eq_one, h_loc_19504, hρ, h_loc_5202, ← Category.assoc,
        ResidueFieldSpecialization.spec_map_comp_2] at hN
      have hN' := congr_arg (fun f => f.left) hN
      simp only [Over.comp_left] at hN'
      obtain ⟨b, hb⟩ := ResidueFieldSpecialization.exists_s_integer_to_valuation_subring j.left h_loc_20054 (CommRingCat.ofHom (res.comp minimal_polynomial_matrix_identity).toRingHom)
        (Spec.map (CommRingCat.ofHom (res.comp reindex_cast_complex).toRingHom)) hN'.symm
      obtain ⟨h, rfl⟩ := Spec.map_surjective b
      have hk : CommRingCat.ofHom (algebraMap k R) ≫ h = CommRingCat.ofHom (algebraMap k L) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have h1 : j.left ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w j
        rw [← h1, ← Category.assoc, hb]
        exact over_object
      let growth_coordinate_locus : R →ₐ[k] L := { h.hom with commutes' := fun c => congr_arg (fun q => q.hom c) hk }
      have h_mem_2490 : specMap_1 growth_coordinate_locus ≫ j = extension_set_of_finset := Over.OverMorphism.ext hb
      refine ⟨h_loc_21393.comp growth_coordinate_locus, ?_, fun y => ⟨?_, ?_⟩⟩
      · rw [← ResidueFieldSpecialization.spec_map_comp_2, Category.assoc, h_mem_2490, extension_size_le]
      · exact ResidueFieldSpecialization.algebraic_of_frobenius_fixed hm (ResidueFieldSpecialization.mem_frobenius_fixed_field_iff.mp (growth_coordinate_locus y).2)
      · have h2 : Spec.map (CommRingCat.ofHom (res.comp reindex_cast_complex).toRingHom) =
            Spec.map (h ≫ CommRingCat.ofHom (res.comp minimal_polynomial_matrix_identity).toRingHom) := by
          rw [Spec.map_comp]
          apply (cancel_mono j.left).mp
          rw [Category.assoc, hb]
          exact hN'
        exact hres (reindex_cast_complex y) (minimal_polynomial_matrix_identity (growth_coordinate_locus y)) (congr_arg (fun q => q.hom y) (Spec.map_injective h2))

end w_arith.AbelianHeights_1.WeierstrassModelHeights
