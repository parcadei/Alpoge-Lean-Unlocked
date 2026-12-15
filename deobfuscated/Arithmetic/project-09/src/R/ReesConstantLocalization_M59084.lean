import Mathlib
import R.ReesConstantLocalization_M20593
import R.LiftUnique_M92452
import R.AppLeTopEqAppTop_M41228
import R.BlowupChartMapApply_M92275
import R.ReesDegreeOneMem_M25636
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

universe u

section h_arg_11057

variable {B A : Type u} [CommRing B] [CommRing A]

def equalizer_mod_ideal (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem mem_difference_ideal_iff (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ equalizer_mod_ideal f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem one_mem_congruence_subring (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ equalizer_mod_ideal f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem zero_mem_congruence_subring (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ equalizer_mod_ideal f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem add_mem_congruence_subring (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ equalizer_mod_ideal f g J) (hy : y ∈ equalizer_mod_ideal f g J) : x + y ∈ equalizer_mod_ideal f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem neg_mem_congruence_subring (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ equalizer_mod_ideal f g J) : -x ∈ equalizer_mod_ideal f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem mul_mem_congruence_subring (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ equalizer_mod_ideal f g J) (hy : y ∈ equalizer_mod_ideal f g J) : x * y ∈ equalizer_mod_ideal f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def congruence_subring (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := equalizer_mod_ideal f g J
  one_mem' := one_mem_congruence_subring f g J
  zero_mem' := zero_mem_congruence_subring f g J
  add_mem' := add_mem_congruence_subring f g J
  neg_mem' := neg_mem_congruence_subring f g J
  mul_mem' := mul_mem_congruence_subring f g J

theorem sub_mem_ideal_of_generators (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ congruence_subring f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end h_arg_11057

private theorem eq_mul_pow_zero {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem mul_add_mul_eq_add_mul {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem sub_self_eq_zero {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_mk_eq_of_mul {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section chart_index_type

variable {R : Type u} [CommRing R]

private theorem rees_constant_localization (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (blowup_chart_map I a t)
      = Localization.mk (↑(rees_degree_zero_equiv I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (rees_degree_one I a))) := by
  rw [rees_localization_membership]
  rfl

private theorem exceptional_power_factorization (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * blowup_chart_map I a (a : R) ^ n = blowup_chart_map I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = rees_degree_one I a ^ m := hm.symm
  have h_loc_8538 : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, coe_rees_degree_one, Polynomial.monomial_pow, one_mul]
  have ten_101 : (blowup_chart_map I a) ((a : R) ^ m) = (blowup_chart_map I a) (a : R) ^ m :=
    map_pow (blowup_chart_map I a) (a : R) m
  by_cases exists_weighted_homogeneous_monic_relation : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ rees_graded_piece I m := by
      rw [← exists_weighted_homogeneous_monic_relation]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (mem_rees_graded_piece I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(rees_degree_zero_equiv I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(rees_degree_zero_equiv I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, h_loc_8538, coe_rees_constant]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← ten_101]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (rees_degree_one I a))
    rw [HomogeneousLocalization.val_mul, rees_constant_localization, rees_constant_localization,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_mk_eq_of_mul _ _ _ _ key
  · have house_zero_2 : (a : R) ^ m = 0 := by
      have h1 := (mem_rees_piece_iff I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => exists_weighted_homogeneous_monic_relation h.symm)
      rw [h_loc_8538] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← ten_101, house_zero_2, map_zero]
    exact mul_zero z

private theorem exists_chart_expression_clearing_denominators (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(blowup_chart_map I a) ∪ Set.range (homogeneous_fraction I a)),
      blowup_chart_map I a r = w * blowup_chart_map I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨blowup_chart_map I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact eq_mul_pow_zero (M := HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, h_loc_23565⟩ := ih s hs
      have h_ne_zero_1195 : blowup_chart_map I a b
          = homogeneous_fraction I a ⟨b, hb⟩ * blowup_chart_map I a (a : R) :=
        blowup_chart_map_eq_fraction_mul I a ⟨b, hb⟩
      refine ⟨w * homogeneous_fraction I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, h_loc_23565, h_ne_zero_1195]
      ring
    · rintro x y ⟨differential_lie_comparison_sigma, hwx, hx⟩ ⟨coordinate_exponent_2, hwy, hy⟩
      refine ⟨differential_lie_comparison_sigma + coordinate_exponent_2, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact mul_add_mul_eq_add_mul differential_lie_comparison_sigma coordinate_exponent_2 _

theorem blowup_chart_generators_closure_eq_top (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(blowup_chart_map I a) ∪ Set.range (homogeneous_fraction I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := exceptional_power_factorization I a z
  obtain ⟨w, hw, h_loc_23565⟩ := exists_chart_expression_clearing_denominators I a n r hr
  have e1 : (z - w) * blowup_chart_map I a (a : R) ^ n
      = z * blowup_chart_map I a (a : R) ^ n - w * blowup_chart_map I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * blowup_chart_map I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← h_loc_23565]
    exact sub_self_eq_zero
      (M := HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) _
  have hnzd : blowup_chart_map I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :=
    pow_mem (blowup_chart_generator_regular I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem blowup_chart_hom_congruence {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (blowup_chart_map I a r) = σ r)
    (hφ' : ∀ r : R, φ' (blowup_chart_map I a r) = σ' r)
    (h_loc_24305 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (homogeneous_fraction I a b) - φ' (homogeneous_fraction I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, h_arg_1370⟩ := Ideal.mem_span_singleton_mul.mp (h_loc_24305 (a : R))
  obtain ⟨d, hd, h_arg_4773⟩ := Ideal.mem_span_singleton_mul.mp (h_loc_24305 (b : R))
  have bounded_field_representation_one : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := h_arg_1370.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (homogeneous_fraction I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, blowup_chart_map_eq_fraction_mul I a b]
  have hb2 : σ' (b : R) = φ' (homogeneous_fraction I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, blowup_chart_map_eq_fraction_mul I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := h_arg_4773.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (homogeneous_fraction I a b) - u * φ' (homogeneous_fraction I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (homogeneous_fraction I a b) - φ' (homogeneous_fraction I a b)
      = d - (1 - u) * φ' (homogeneous_fraction I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ bounded_field_representation_one)

end chart_index_type

section Geometry

variable {R : Type u} [CommRing R]

private theorem base_to_sections_comp {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    base_to_sections_map (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (base_to_sections_map ρ V r) := by
  rw [spec_section_pullback, spec_section_pullback]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem mem_ideal_of_subscheme_restriction_zero {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem subscheme_sections_eq_zero_of_mem {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem app_le_top_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem app_le_congr_1 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem base_sections_difference {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (h_loc_19329 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    base_to_sections_map ρ (V : W.Opens) r - base_to_sections_map ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply mem_ideal_of_subscheme_restriction_zero
  have h1 : base_to_sections_map (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = base_to_sections_map (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [h_loc_19329]
  rw [base_to_sections_comp 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    base_to_sections_comp 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem blowup_chart_sections_lift (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ ideal_scheme I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(blowup_chart_morphism I a).base)
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (blowup_chart_morphism I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (away_to_pullback_sections I k a V hk z) := by
  have h_loc_9802 : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).Opens)
      ≤ (Opens.map (blowup_chart_morphism I a).base).obj
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have h_loc_2874 : (CommRingCat.Hom.hom (Scheme.Hom.appLE (blowup_chart_morphism I a)
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) ⊤ h_loc_9802))
        ((CommRingCat.Hom.hom (away_iso_chart_sections I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv) z := by
    rw [away_iso_chart_sections_apply, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (blowup_chart_morphism I a)
          ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) ⊤ h_loc_9802
        = (Scheme.Hom.appIso (blowup_chart_morphism I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (blowup_chart_morphism I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (blowup_chart_morphism I a) (p ≫ k) hrange
  have h_loc_20666 : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (blowup_chart_morphism I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have h_loc_3471 : Scheme.Hom.appLE (blowup_chart_morphism I a)
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) ⊤ h_loc_9802
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (blowup_chart_morphism I a) (p ≫ k) hrange) ⊤ ⊤ h_loc_20666
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact app_le_congr_1 hlift _ _ _ _
  rw [app_le_top_top _ h_loc_20666] at h_loc_3471
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (away_iso_chart_sections I a).hom) z)) h_loc_3471
  simp only [CommRingCat.comp_apply] at happ
  rw [h_loc_2874, ← away_to_pullback_sections_apply] at happ
  exact happ

theorem blowup_chart_comparison_on_affine_open (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ ideal_scheme I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (h_loc_24305 : ∀ z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a),
      away_to_pullback_sections I h a (V : W.Opens) hV z - away_to_pullback_sections I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ ideal_scheme I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(blowup_chart_morphism I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (blowup_chart_morphism I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have h_loc_5765 : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, subscheme_sections_eq_zero_of_mem 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [blowup_chart_sections_lift I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      blowup_chart_sections_lift I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := h_loc_5765 _ (h_loc_24305 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h hV)
      = IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).toSpecΓ
        = IsOpenImmersion.lift (blowup_chart_morphism I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (blowup_chart_morphism I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (blowup_chart_morphism I a) _ (hrange h' hV'), hfin]

private theorem sections_congr_of_subscheme_agreement (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_arg_2636 : W.IdealSheafData) (V : W.affineOpens)
    (h_loc_19329 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (ideal_sheaf_of_ideal I).comap ρ * h_arg_2636 = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hlo_136 : ((ideal_sheaf_of_ideal I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    base_to_sections_map ρ (V : W.Opens) r - base_to_sections_map ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * h_arg_2636.ideal V := by
  have h1 := base_sections_difference ρ ρ' 𝔞 h_loc_19329 V r
  rw [← hfac] at h1
  rw [← hlo_136]
  exact h1

private theorem blowup_chart_lifts_agree_locally (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ ideal_scheme I) (h_arg_2636 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hnzd : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)
      = u * base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R))
    (h_loc_24305 : ∀ r : R, base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) r
        - base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) r
      ∈ Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)}
          * h_arg_2636.ideal V)
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    away_to_pullback_sections I h a (V : W.Opens) hV z - away_to_pullback_sections I h' a (V : W.Opens) hV' z
      ∈ h_arg_2636.ideal V := by
  refine sub_mem_ideal_of_generators (away_to_pullback_sections I h a (V : W.Opens) hV)
    (away_to_pullback_sections I h' a (V : W.Opens) hV') (h_arg_2636.ideal V)
    (Set.range ⇑(blowup_chart_map I a) ∪ Set.range (homogeneous_fraction I a))
    (blowup_chart_generators_closure_eq_top I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨exi_122, rfl⟩)
  · rw [blowup_chart_map_apply, blowup_chart_map_apply]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (h_loc_24305 r))).2
  · exact blowup_chart_hom_congruence I a (away_to_pullback_sections I h a (V : W.Opens) hV)
      (away_to_pullback_sections I h' a (V : W.Opens) hV')
      (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens))
      (base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens)) (h_arg_2636.ideal V)
      (blowup_chart_map_apply I h a (V : W.Opens) hV)
      (blowup_chart_map_apply I h' a (V : W.Opens) hV')
      h_loc_24305 hnzd u hu exi_122

theorem blowup_lift_agreement_of_factorization (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ ideal_scheme I) (𝔞 h_arg_2636 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (h_loc_19329 : 𝔞.subschemeι ≫ (h ≫ SchemeBlowup.ideal_scheme_morphism I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemeBlowup.ideal_scheme_morphism I))
    (positive_matrix_family_data : (ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)
      = (ideal_sheaf_of_ideal I).comap (h' ≫ SchemeBlowup.ideal_scheme_morphism I))
    (hfac : (ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I) * h_arg_2636 = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤))
    (hnzd : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hlo_136 : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map h_arg_2636.subschemeι.base).obj (V : W.Opens)) ≫ h_arg_2636.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map h_arg_2636.subschemeι.base).obj (V : W.Opens)) ≫ h_arg_2636.subschemeι ≫ h' := by
  have hmem : base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)
      ∈ Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)} := by
    rw [← hlo_136, positive_matrix_family_data, blowup_pullback_ideal_eq_span I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine blowup_chart_comparison_on_affine_open I h h' a h_arg_2636 V hV hV' (fun z => ?_)
  refine blowup_chart_lifts_agree_locally I h h' h_arg_2636 a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact sections_congr_of_subscheme_agreement I (h ≫ SchemeBlowup.ideal_scheme_morphism I) (h' ≫ SchemeBlowup.ideal_scheme_morphism I) 𝔞 h_arg_2636 V
    h_loc_19329 hfac (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)) hlo_136 r

theorem blowup_lift_agreement_of_equal_pullbacks (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ ideal_scheme I) (𝔞 h_arg_2636 : W.IdealSheafData)
    (h_loc_19329 : 𝔞.subschemeι ≫ (h ≫ SchemeBlowup.ideal_scheme_morphism I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemeBlowup.ideal_scheme_morphism I))
    (positive_matrix_family_data : (ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)
      = (ideal_sheaf_of_ideal I).comap (h' ≫ SchemeBlowup.ideal_scheme_morphism I))
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (hfac : (ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I) * h_arg_2636 = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map h_arg_2636.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map h_arg_2636.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) ∧
      base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V'
        = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, h_arg_10613, h_arg_14381⟩ := exists_affine_blowup_chart_neighborhood I h h_loc_21380 w
  have h_loc_15923 : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)} :=
    blowup_pullback_ideal_eq_span I h a V h_arg_10613
  have hsub := base_sections_difference (h ≫ SchemeBlowup.ideal_scheme_morphism I)
    (h' ≫ SchemeBlowup.ideal_scheme_morphism I) 𝔞 h_loc_19329 V (a : R)
  have hmul : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I) * h_arg_2636).ideal V
      = ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V * h_arg_2636.ideal V := rfl
  rw [← hfac, hmul, h_loc_15923] at hsub
  obtain ⟨c, hc, h_loc_5494⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with h_arg_5757
  have hf'' : base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)
      = base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R) * f := by
    rw [h_arg_5757]
    linear_combination h_loc_5494
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have h_loc_18154 : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have h_le_5483 : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_chart_morphism I a)).obj ⊤) := le_trans hle h_arg_10613
  have commuting_matrix_polynomial_relation : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal
        ⟨W.basicOpen f, h_loc_18154⟩
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen f) (a : R)} :=
    blowup_pullback_ideal_eq_span I h a ⟨W.basicOpen f, h_loc_18154⟩ h_le_5483
  have h_loc_5976 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)) :=
    base_sections_restrict_1 (h ≫ SchemeBlowup.ideal_scheme_morphism I) hle (a : R)
  have h_loc_9994 : base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)) :=
    base_sections_restrict_1 (h' ≫ SchemeBlowup.ideal_scheme_morphism I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have h_loc_6358 : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap h_arg_14381
  have h_loc_15836 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [h_loc_5976]
    exact h_loc_6358
  have h_loc_22314 : ideal_sheaf_condition_3
      ((ideal_sheaf_of_ideal I).comap (h' ≫ SchemeBlowup.ideal_scheme_morphism I)) := by
    rw [← positive_matrix_family_data]
    exact h_loc_21380
  have h_loc_1980 : ((ideal_sheaf_of_ideal I).comap (h' ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal
        ⟨W.basicOpen f, h_loc_18154⟩
      = Ideal.span {base_to_sections_map (h' ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen f) (a : R)} := by
    rw [← positive_matrix_family_data, commuting_matrix_polynomial_relation, h_loc_5976, h_loc_9994, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map h_arg_2636.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map h_arg_2636.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app h_arg_2636.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app h_arg_2636.subschemeι (V : W.Opens))) f = 1
      rw [h_arg_5757, map_sub, map_one, subscheme_sections_eq_zero_of_mem h_arg_2636 V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, h_loc_18154⟩, hwV, hpre, h_le_5483, ?_, h_loc_15836, commuting_matrix_polynomial_relation⟩
  intro x hx
  have h_loc_9120 := blowup_chart_local_factorization I h' h_loc_22314 x a
    ⟨⟨W.basicOpen f, h_loc_18154⟩, hx, h_loc_1980⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at h_loc_9120
  exact h_loc_9120

theorem affine_agreement_of_comap_eq (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_arg_2636 : W.IdealSheafData)
    (h h' : W ⟶ ideal_scheme I)
    (h_loc_19329 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (positive_matrix_family_data : (ideal_sheaf_of_ideal I).comap ρ = (ideal_sheaf_of_ideal I).comap ρ')
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap ρ))
    (hfac : (ideal_sheaf_of_ideal I).comap ρ * h_arg_2636 = 𝔞)
    (hh : h ≫ SchemeBlowup.ideal_scheme_morphism I = ρ)
    (hh' : h' ≫ SchemeBlowup.ideal_scheme_morphism I = ρ') :
    h_arg_2636.subschemeι ≫ h = h_arg_2636.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre h_ne_zero_518 h_arg_1624 hn hs using
    blowup_lift_agreement_of_equal_pullbacks I h h' 𝔞 h_arg_2636 h_loc_19329 positive_matrix_family_data h_loc_21380 hfac
  have hcov : ∀ z : ↥(h_arg_2636.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨h_arg_2636.subschemeι.base z, ⟨z, hw (h_arg_2636.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_arg_2636.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map h_arg_2636.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_arg_2636.subschemeι ≫ h')
  rw [← hpre w]
  exact blowup_lift_agreement_of_factorization I h h' 𝔞 h_arg_2636 (a w) (V' w) h_loc_19329 positive_matrix_family_data hfac
    (h_ne_zero_518 w) (h_arg_1624 w) (hn w) (hs w)

end Geometry

end SchemeGeometry_7
