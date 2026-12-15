import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace Lang_1

variable {k : Type} [Field k]

lemma spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap_1 ψ ≫ specMap_1 φ = specMap_1 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap_1, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma frobenius_scaling_naturality [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : frobenius_scaling_of_pow_mem_subring k S m ≫ specMap_1 ψ = specMap_1 ψ ≫ frobenius_scaling_of_pow_mem_subring k R m := by
  rw [frobenius_scaling_of_pow_mem_subring, frobenius_scaling_of_pow_mem_subring, spec_map_comp_2, spec_map_comp_2]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma spec_map_factorization {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma mem_valuation_subring_of_pow_eq_self {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end Lang_1

open Lang_1 in
theorem number_field_valuation_bound_holds_1 : lifted_basis_valuation_bound := by
  intro h_arg_12601 h_le_8207 h_loc_8050 k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.coordinate_field_of_two_families)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.coordinate_field_of_two_families ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := h_loc_8050 k B m x hm rfl

  obtain ⟨x0, pair_eq_code_of_equality, hP⟩ : ∃ (x0 : X) (pair_eq_code_of_equality : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map pair_eq_code_of_equality ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.coordinate_field_of_two_families :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := h_arg_12601 (X.presheaf.stalk x0) B.coordinate_field_of_two_families Ω (j.toRingHom.comp i)
    pair_eq_code_of_equality.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.coordinate_field_of_two_families c ∈ O := fun c =>
    mem_valuation_subring_of_pow_eq_self O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.coordinate_field_of_two_families).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.coordinate_field_of_two_families := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨matrix_lattice_of_coprime_level, hxt⟩ := (h_le_8207 k O B.coordinate_field_of_two_families B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.coordinate_field_of_two_families) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.coordinate_field_of_two_families →+* B.coordinate_field_of_two_families) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply spec_map_factorization (algebraMap O B.coordinate_field_of_two_families) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have lie_bracket_eq_zero_of_ne : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := lie_bracket_eq_zero_of_ne }
  have h_loc_8862 : specMap_1 (IsScalarTower.toAlgHom k O B.coordinate_field_of_two_families) ≫ matrix_lattice_of_coprime_level = x := hxt
  have decode_assignment : specMap_1 (IsScalarTower.toAlgHom k O B.coordinate_field_of_two_families) ≫ z = specMap_1 j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.coordinate_field_of_two_families)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.coordinate_field_of_two_families →+* B.coordinate_field_of_two_families)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : specMap_1 e' ≫ z = P := Over.OverMorphism.ext hPz
  have indexed_polynomial_row : frobenius_scaling_of_pow_mem_subring k O m ≫ matrix_lattice_of_coprime_level = z * matrix_lattice_of_coprime_level := by
    apply (h_le_8207 k O B.coordinate_field_of_two_families B.toOver B.proper).1
    show specMap_1 (IsScalarTower.toAlgHom k O B.coordinate_field_of_two_families) ≫ frobenius_scaling_of_pow_mem_subring k O m ≫ matrix_lattice_of_coprime_level =
      specMap_1 (IsScalarTower.toAlgHom k O B.coordinate_field_of_two_families) ≫ (z * matrix_lattice_of_coprime_level)
    rw [← Category.assoc, ← frobenius_scaling_naturality, Category.assoc, h_loc_8862, hj, MonObj.comp_mul, decode_assignment, h_loc_8862]
  refine ⟨specMap_1 e' ≫ matrix_lattice_of_coprime_level, ?_⟩
  rw [← Category.assoc, frobenius_scaling_naturality, Category.assoc, indexed_polynomial_row, MonObj.comp_mul, E2]

end w_arith.AbelianHeights_1.WeierstrassModelHeights
