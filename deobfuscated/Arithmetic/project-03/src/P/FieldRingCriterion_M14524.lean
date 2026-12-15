module
public import P.DirectionalValuationBoundOfTop_M00119

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
open CategoryTheory AlgebraicGeometry

private lemma from_spec_stalk_app_eq_germ {X : Scheme} (x : X) (V : X.Opens) (hx : x ∈ V) (e)
    (t : Γ(X, V)) :
    (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom ((X.fromSpecStalk x).appLE V ⊤ e t) =
      X.presheaf.germ V x hx t := by
  have H : (X.fromSpecStalk x).appLE V ⊤ e ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ V x hx := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc,
      show (homOfLE le_top).op ≫ (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) from rfl]
    simp
  exact congr($H t)

private lemma spec_map_comp_app {X : Scheme} {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    (h : Spec (.of A) ⟶ X) (U : X.Opens) (e e') (t : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom ι) ≫ h).appLE U ⊤ e t) =
      ι ((Scheme.ΓSpecIso (.of A)).hom (h.appLE U ⊤ e' t)) := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ι)) h U ⊤ ⊤ e' le_rfl]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι)
  exact congr($this (h.appLE U ⊤ e' t))

public theorem field_ring_criterion_1 : generic_point_lift_range_condition := by
  intro L R _ _ _ A 𝒩 O _ _ ι h hh
  refine ⟨h (IsLocalRing.closedPoint O), ?_⟩
  rintro _ ⟨U, h_loc_11508, eva_108, s, rfl⟩
  have hU : ⊤ ≤ h ⁻¹ᵁ U := (IsLocalRing.closed_point_mem_iff.mp h_loc_11508).ge
  refine ⟨(Scheme.ΓSpecIso (.of O)).hom (h.appLE U ⊤ hU s), ?_⟩
  have key : ∀ (f : Spec (.of A.coordinate_field_of_two_families) ⟶ 𝒩.left) (e : ⊤ ≤ f ⁻¹ᵁ U),
      f = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top →
      (Scheme.ΓSpecIso (.of A.coordinate_field_of_two_families)).hom (f.appLE U ⊤ e s) =
        A.toOver.left.germToFunctionField (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U) (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U s) := by
    rintro f e rfl
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    exact from_spec_stalk_app_eq_germ _ _ _ _ _
  rw [← spec_map_comp_app ι h U (fun _ _ => hU trivial) hU s]
  exact key _ _ hh

end w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
