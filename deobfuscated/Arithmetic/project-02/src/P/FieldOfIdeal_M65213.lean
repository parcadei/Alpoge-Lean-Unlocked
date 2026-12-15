import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_of_ideal_1

theorem transfer {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (e : R ≃+* R') (ψ : A ≃+* A')
    (h : ∀ r, ψ (algebraMap R A r) = algebraMap R' A' (e r)) :
    (Module.Finite R' A' → Module.Finite R A) ∧
      (Algebra.FormallyUnramified R' A' → Algebra.FormallyUnramified R A) := by
  let : Algebra R R' := e.toRingHom.toAlgebra
  let : Algebra R A' := ((algebraMap R' A').comp e.toRingHom).toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A ≃ₐ[R] A' := { ψ with commutes' := h }
  have hs : Function.Surjective (algebraMap R R') := e.surjective
  constructor
  · intro _
    have : Module.Finite R R' := Module.Finite.of_surjective (Algebra.linearMap R R') hs
    have : Module.Finite R A' := Module.Finite.trans R' A'
    exact Module.Finite.equiv ψ'.symm.toLinearEquiv
  · intro _
    have : Algebra.FormallyUnramified R R' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId R R') hs
    have : Algebra.FormallyUnramified R A' := Algebra.FormallyUnramified.comp R R' A'
    exact Algebra.FormallyUnramified.of_equiv ψ'.symm

end field_of_ideal_1

theorem field_of_ideal_1 : field_transcendence_condition := by
  intro b hne_107 h_finite_24 F K _ _ _ _ g w O j hO hg ht hg0 T I hI hD
  obtain ⟨ι, μ, O', B, hdisc, h_loc_12522, hB, hlo_136, eval2_smul_of_is_homogeneous, hfin, h_loc_23147⟩ := hD
  have e : O' = O.toSubring := Subring.ext fun a => (h_loc_12522 a).trans (hO a).symm
  subst e
  obtain ⟨V, φ, hfoc, hV⟩ := h_finite_24 F K g w O j hO hg ht hg0 ι μ B hdisc hB hlo_136 eval2_smul_of_is_homogeneous
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, -, -, -⟩ := hne_107 F K g w O j hO hg ht V φ hfoc
  have hreg := (b.absolute_value_extension_laws F K g j hg ht).1
  refine ⟨V, φ, hfoc, ?_⟩
  have hmem : ∀ c : exists_seq_lift_with_algebraic_extension O φ.1, j c.1 ∈ regular_away_from_pole_algebra j := fun c =>
    (hreg _).2 ⟨c.1, ((nonvanishing_on_closed_ball_of_frequently c.1).1 c.2).1, rfl⟩
  have h_loc_15134 : ∀ c : exists_seq_lift_with_algebraic_extension O φ.1, (⟨j c.1, hmem c⟩ : regular_away_from_pole_algebra j) ∈ B := fun c =>
    (hV c.1 _ rfl).2 ((nonvanishing_on_closed_ball_of_frequently c.1).1 c.2).2
  let psi_cast_add : exists_seq_lift_with_algebraic_extension O φ.1 →+* B :=
    { toFun := fun c => ⟨⟨j c.1, hmem c⟩, h_loc_15134 c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective psi_cast_add := fun x y hxy => by
    have := congrArg (fun z : B => z.1.1) hxy
    exact Subtype.ext (j.toRingHom.injective this)
  have hsurj : Function.Surjective psi_cast_add := by
    intro z
    obtain ⟨f, hf, hfz⟩ := (hreg z.1.1).1 z.1.2
    have h_ne_zero_128 : f ∈ V := (hV f z.1 hfz).1 z.2
    exact ⟨⟨f, (nonvanishing_on_closed_ball_of_frequently f).2 ⟨hf, h_ne_zero_128⟩⟩, Subtype.ext (Subtype.ext hfz)⟩
  let ψ := RingEquiv.ofBijective psi_cast_add ⟨hinj, hsurj⟩
  let J : Ideal (exists_seq_lift_with_algebraic_extension O φ.1) := (I.comap B.val).comap (ψ : exists_seq_lift_with_algebraic_extension O φ.1 →+* B)
  have blo_104 : I.comap B.val = J.map (ψ : exists_seq_lift_with_algebraic_extension O φ.1 →+* B) :=
    (Ideal.map_comap_of_surjective (ψ : exists_seq_lift_with_algebraic_extension O φ.1 →+* B) ψ.surjective _).symm
  let Q := Ideal.quotientEquiv J (I.comap B.val) ψ blo_104
  let e : O ≃+* O.toSubring :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hc : ∀ r, Q (algebraMap O _ r) = algebraMap O.toSubring _ (e r) := by
    intro r
    show Q (Ideal.Quotient.mk J (algebraMap O _ r)) =
      Ideal.Quotient.mk (I.comap B.val) (algebraMap O.toSubring B (e r))
    rw [Ideal.quotientEquiv_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    show j (algebraMap F K r.1) = algebraMap F _ r.1
    exact j.commutes r.1
  exact ⟨J, fun c => hI c.1 (ψ c).1 rfl, (field_of_ideal_1.transfer e Q hc).1 hfin,
    (field_of_ideal_1.transfer e Q hc).2 h_loc_23147⟩

end w_arith.SmoothCurve_1
