import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.BlowupChartCoordinateApply_M68617
import R.NotMemSupportOfRestrictEqTop_M78761
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.NotMemSupportOfRestrictEqTop_M95398
import R.RestrictEqTopOfLe_M81565
import R.CoordinateMemNonZeroDivisors_M69633
import R.EtaleCoordinateChart_M97060
import R.MemBasicOpenIffNotMemPrime_M04562
import R.IdealSpanRestrict_M32175
import R.CoordinateIdealSpanRestriction_M33473
import R.OpenLePreimageTop_M26590
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

section h_arg_9015

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem app_le_restrict_apply {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end h_arg_9015

section h_arg_11429

variable {X : Scheme.{u}}

theorem restriction_mem_prime_iff {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := mem_basic_open_of_not_mem_prime hU (hVU hx) f hf
    refine not_mem_basic_open_of_mem_prime hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      mem_basic_open_of_not_mem_prime hV hx _ hf
    rw [hbo] at hxb
    exact not_mem_basic_open_of_mem_prime hU (hVU hx) f hmem hxb.2

end h_arg_11429

section h_arg_6795

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem jacobian_det_mul_congr {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h_loc_21243 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with wed_100 | hxb
    · simp [Matrix.mul_diagonal, wed_100]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, h_loc_21243,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem jacobian_det_map_units {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (h_loc_2985 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (dif_105 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have h_loc_21243 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [h_loc_2985, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, h_loc_21243]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := jacobian_det_mul_congr (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (dif_105.mul hp))

end h_arg_6795

section h_arg_6803

theorem etale_coordinate_derivations_1 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (PolynomialGeometry.kaehler_differential_basis k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => PolynomialGeometry.coordinate_derivation_2 k ι S i (w j)).det := by
  have hM : (PolynomialGeometry.kaehler_differential_basis k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => PolynomialGeometry.coordinate_derivation_2 k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [PolynomialGeometry.partial_eq_differential_coordinate]
  rw [Module.Basis.det_apply, hM]

end h_arg_6803

section PoleBoundData

private theorem prime_ideal_of_map {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      mem_basic_open_of_not_mem_prime hW hy _ hcon
    rw [← hbo s] at hyb
    exact not_mem_basic_open_of_mem_prime hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      mem_basic_open_of_not_mem_prime hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact not_mem_basic_open_of_mem_prime hW hy _ hs hyb

private theorem exists_subscheme_point_of_mem_support {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem exists_basic_open_subscheme {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have h_loc_20194 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_preimage_subscheme H hU
  obtain ⟨g, h_le_472, hyg⟩ :=
    h_loc_20194.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans h_le_472 inf_le_left

private theorem span_image_eq_of_associated {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem coordinate_assignment_injective_1 {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (h_loc_23312 : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (h_loc_1747 : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (degree_budget : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (h_mem_847 : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ sec_103 : {sec_103 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨sec_103, i₀, hi₀, h_loc_18427⟩
    obtain ⟨b, hb⟩ := h_mem_847 i₀ hi₀ _ h_loc_18427
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := h_loc_23312 i₀ i hi₀ hi _ h_loc_18427 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ h_ne_zero_181
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [h_ne_zero_181]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := h_loc_1747 i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {sec_103 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ sec_103, g sec_103 = b}, ∀ sec_103, ((e1 sec_103 : {b : Fin m // ∃ sec_103, g sec_103 = b}) : Fin m)
        = g sec_103 := by
    refine ⟨Equiv.ofBijective (fun sec_103 => ⟨g sec_103, ⟨sec_103, rfl⟩⟩) ⟨?_, ?_⟩, fun sec_103 => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, sec_103, rfl⟩
      exact ⟨sec_103, rfl⟩
  obtain ⟨e1, h_arg_1901⟩ := he1
  have h_loc_25005 : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {sec_103 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {sec_103 : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ sec_103, g sec_103 = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ sec_103, g sec_103 = b} :=
    Fintype.card_subtype_compl _
  have h_le_5071 := Fintype.card_congr e1
  have h_loc_8378 : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {sec_103 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((sec_103 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ sec_103, g sec_103 = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (sec_103 : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((sec_103 : Fin n))), σ sec_103 = g ⟨sec_103, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun sec_103 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((sec_103 : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ sec_103, g sec_103 = b))), ?_⟩
    intro sec_103 hQ
    have hsymm : (Equiv.sumCompl (fun sec_103 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((sec_103 : Fin n)))).symm sec_103 = Sum.inl ⟨sec_103, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ sec_103, g sec_103 = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun sec_103 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((sec_103 : Fin n)))).symm sec_103)) = g ⟨sec_103, hQ⟩
    rw [hsymm]
    show ((e1 ⟨sec_103, hQ⟩ : {b : Fin m // ∃ sec_103, g sec_103 = b}) : Fin m) = g ⟨sec_103, hQ⟩
    exact h_arg_1901 ⟨sec_103, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have h_loc_18113 : j ≠ j₀ := by
    intro hcon
    exact degree_budget i hi (by rw [hγ, hcon])
  have h_ne_zero_1135 : ∃ i', i' < len ∧ γ i' = some (((⟨j, h_loc_18113⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, h_loc_18113⟩, h_ne_zero_1135⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, h_loc_18113⟩, h_ne_zero_1135⟩ i hi hγ).symm.trans hb)
  have h_loc_9138 : σ ⟨j, h_loc_18113⟩ = b := by
    rw [hσ ⟨j, h_loc_18113⟩ h_ne_zero_1135, hgb]
  have hfin : σ.symm b = ⟨j, h_loc_18113⟩ := by
    rw [← h_loc_9138, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end PoleBoundData

section homogeneous_test_restricted_valuation_condition

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem smooth_hypersurface_coordinates {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (etale_partial_derivative hU c (complement_order_embedding n {j₀} i) r)
      = etale_partial_derivative (affine_preimage_subscheme H hU)
          (c.restrict_etale_chart hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have h_loc_20194 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_preimage_subscheme H hU
  let h_loc_17416 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_12559 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    sections_algebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let h_loc_15196 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_loc_11912 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.etale_chart_is_scalar_tower
  have h_loc_22243 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  let h_loc_16440 : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrict_etale_chart hU H {j₀} hH).algebra
  have h_loc_3187 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.restrict_etale_chart hU H {j₀} hH).etale_chart_is_scalar_tower
  have h_loc_23583 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.restrict_etale_chart hU H {j₀} hH).formally_etale_of_affine_chart h_loc_20194
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact map_base_section k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have h_surj_2 : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have exists_det_difference_representation : RingHom.ker π.toRingHom = Ideal.span ({c.exists_geometric_bound_of_generators j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.exists_geometric_bound_of_generators '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.ideal_eq_span_coordinates hU H {j₀} hH
    have h3 : (c.exists_geometric_bound_of_generators '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.exists_geometric_bound_of_generators j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have eva_108 : complement_order_embedding n {j₀} i ≠ j₀ := by
    have hnm := complement_embedding_not_mem n {j₀} i
    simpa using hnm
  have hD0 : (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complement_order_embedding n {j₀} i))) (c.exists_geometric_bound_of_generators j₀) = 0 := by
    rw [← c.etale_coordinate_ulift j₀]
    refine PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complement_order_embedding n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact eva_108 (congrArg ULift.down hcon)
  set δ := PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (complement_order_embedding n {j₀} i)) with h_arg_13908
  set δ' := descend_derivation_2 π h_surj_2 (c.exists_geometric_bound_of_generators j₀) exists_det_difference_representation δ hD0 with h_arg_14514
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    quotient_derivation_apply π h_surj_2 (c.exists_geometric_bound_of_generators j₀) exists_det_difference_representation δ hD0 z
  have com_102 : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : PolynomialGeometry.exists_geometric_bound_of_generators k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.restrict_etale_chart hU H {j₀} hH).exists_geometric_bound_of_generators b.down :=
      (c.restrict_etale_chart hU H {j₀} hH).etale_coordinate_ulift b.down
    have hcd : (c.restrict_etale_chart hU H {j₀} hH).exists_geometric_bound_of_generators b.down
        = π (c.exists_geometric_bound_of_generators (complement_order_embedding n {j₀} b.down)) :=
      EtaleCoordinateChart.restricted_chart_coordinate c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.exists_geometric_bound_of_generators (complement_order_embedding n {j₀} b.down)) = 1 := by
        rw [hb, h_arg_13908, ← c.etale_coordinate_ulift (complement_order_embedding n {j₀} i)]
        exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complement_order_embedding n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.exists_geometric_bound_of_generators (complement_order_embedding n {j₀} b.down)) = 0 := by
        rw [h_arg_13908, ← c.etale_coordinate_ulift (complement_order_embedding n {j₀} b.down)]
        refine PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (complement_order_embedding n {j₀} i)) (ULift.up (complement_order_embedding n {j₀} b.down)) ?_
        intro hcon
        exact hb ((complement_order_embedding n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have h_loc_23901 : δ' = PolynomialGeometry.coordinate_derivation_2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [PolynomialGeometry.derivation_eq_sum_coordinate_derivations k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [com_102]
  show π (δ r) = PolynomialGeometry.coordinate_derivation_2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← h_loc_23901]
  exact (hdesc r).symm

end homogeneous_test_restricted_valuation_condition

section analytic_image_condition_3

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem boundary_resolution_on_subscheme (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : ideal_sheaves_over_field p (H :: N))
    (int_109 : boundary_resolution_condition (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    subscheme_boundary_condition p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (ideal_le_nested_ker H Z) hx
  have h_loc_15693 : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have h_finite : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := exists_subscheme_point_of_mem_support H hxH
  obtain ⟨U₀, h_arg_9068, n₀, c₀, a₀, h_arg_798, h_arg_8466, h_arg_11016⟩ := hN.2 x
  obtain ⟨U₁, hU₁, h_arg_3544, h_arg_11430⟩ := exists_isAffineOpen_mem_and_subset h_arg_9068
  have h_loc_22199 : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → restrict_ideal_sheaf ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          restrict_ideal_sheaf ((H :: N)[i]'hi) U₁ = (c₀.exists_algebraically_closed_lift h_arg_11430).coordinate_stratum_ideal_1 {j}) := by
    intro i hi
    exact ⟨fun hn => restrict_eq_top_of_le _ h_arg_11430 (h_arg_8466 i hi hn),
      fun j hj => restrict_coordinate_ideal h_arg_11430 c₀ _ {j} (h_arg_11016 i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, h_loc_18213⟩ :=
    local_boundary_description (H :: N) x U₁ hU₁ h_arg_3544 (c₀.exists_algebraically_closed_lift h_arg_11430) a₀ h_loc_22199
      (fun i i' hi hi' j h1 h2 => h_arg_798 i hi i' hi' j h1 h2)
  have h_lt_804 : 0 < (H :: N).length := by simp
  have h_ne_zero_173 : restrict_ideal_sheaf ((H :: N)[0]'h_lt_804) U = restrict_ideal_sheaf H U := by simp
  obtain ⟨j₀, degree_budget⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (not_mem_support_of_restrict_eq_top H U x hxU ?_)
        rw [← h_ne_zero_173]
        exact (hdesc 0 h_lt_804).1 hc
    | some j => exact ⟨j, rfl⟩
  have h_le_936 : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j₀} := by
    rw [← h_ne_zero_173]
    exact (hdesc 0 h_lt_804).2 j₀ degree_budget
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have h_loc_20194 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_preimage_subscheme H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (h_loc_20194.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact prime_ideal_of_map H.subschemeι hU h_loc_20194 hyU
  have h_loc_17408 : y ∈ Z.support := by
    refine mem_support_of_ideal_le_prime Z h_loc_20194 hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have h_mem_1638 : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [nested_ideal_eq_comap H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := ideal_le_prime_of_mem_support (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx h_mem_1638
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', h_inj_67, h_loc_18803, h_arg_13223, h_loc_6571⟩ := int_109 y h_loc_17408
  obtain ⟨V₁, hV₁, h_arg_13652, h_arg_11171⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', h_loc_16656, h_arg_12830, h_arg_6869, h_loc_21010⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := exists_basic_open_subscheme H hU V₁ hyU h_arg_13652
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have h_loc_4638 : x ∈ U' := by
    rw [← hyx]
    exact h_arg_12830
  have h_loc_16376 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := affine_preimage_subscheme H h_loc_16656
  have h_loc_6478 : restrict_ideal_sheaf H U' = (c.exists_algebraically_closed_lift h_loc_21010).coordinate_stratum_ideal_1 {j₀} :=
    restrict_coordinate_ideal h_loc_21010 c H {j₀} h_le_936
  have h_loc_12336 : restrict_ideal_sheaf Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).coordinate_stratum_ideal_1 S' := by
    have h1 : restrict_ideal_sheaf Z V₁ = (c'.exists_algebraically_closed_lift h_arg_11171).coordinate_stratum_ideal_1 S' :=
      restrict_coordinate_ideal h_arg_11171 c' Z S' h_loc_6571
    exact restrict_coordinate_ideal h_arg_6869 (c'.exists_algebraically_closed_lift h_arg_11171) Z S' h1
  have hmn : m + 1 = n :=
    restrict_chart_hypersurface p H h_loc_16656 (c.exists_algebraically_closed_lift h_loc_21010) j₀ h_loc_6478 h_loc_16376
      ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869) y h_arg_12830 h_arg_12830
  have h_loc_6779 : (h_loc_16656.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (h_loc_16376.primeIdealOf ⟨y, h_arg_12830⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (⟨H.subschemeι.base y, h_arg_12830⟩ : ↥U') = ⟨x, h_loc_4638⟩ := Subtype.ext hyx
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact prime_ideal_of_map H.subschemeι h_loc_16656 h_loc_16376 h_arg_12830
  have h_surj_2 : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', h_loc_16656⟩
  have h_loc_3089 : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_loc_16376⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', h_loc_16656⟩) := fun D =>
    Scheme.IdealSheafData.comap_ideal_affine D H.subschemeι ⟨U', h_loc_16656⟩
      ⟨H.subschemeι ⁻¹ᵁ U', h_loc_16376⟩ le_rfl
  have h_loc_18309 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      restrict_ideal_sheaf (N[i]'hi) U' = (c.exists_algebraically_closed_lift h_loc_21010).coordinate_stratum_ideal_1 {j} := by
    intro i hi j hij
    refine restrict_coordinate_ideal h_loc_21010 c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have h_loc_6434 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ hU hxU ?_
    have local_valuation_transfer_of_variable_family : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.exists_geometric_bound_of_generators '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.ideal_eq_span_coordinates hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [local_valuation_transfer_of_variable_family, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have h_loc_15441 : j' = j := by simpa using hj'
    subst h_loc_15441
    exact h_loc_18213 (i + 1) (by simpa using hi) j' hij
  have h_loc_4338 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine mem_support_of_ideal_le_prime _ h_loc_16376 h_arg_12830 ?_
    rw [h_loc_3089, Ideal.map_le_iff_le_comap, ← h_loc_6779]
    exact ideal_le_prime_of_mem_support _ h_loc_16656 h_loc_4638 (h_loc_6434 i hi j hij)
  have h_loc_25139 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have h_lt_860 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := h_loc_18803 i h_lt_860 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_860)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have h_mem_1482 : restrict_ideal_sheaf ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          restrict_eq_top_of_le _ (le_trans h_arg_6869 h_arg_11171) htop
        exact not_mem_support_of_restrict_eq_top _ _ y h_arg_12830 h_mem_1482 (h_loc_4338 i hi j hij)
  have h_loc_1747 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact h_inj_67 i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have h_loc_23312 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have h_loc_23181 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) h_lt_804 (by simpa using hi) j₀ degree_budget hcon
    omega
  obtain ⟨ρ, hρ⟩ := coordinate_assignment_injective_1 hmn j₀ N.length (fun i => γ (i + 1)) a'
    h_loc_23312 h_loc_1747 h_loc_23181 (fun i hi j hij => h_loc_25139 i hi j hij)
  have h_loc_11177 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b) ∧
      ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b ∈
        (h_loc_16376.primeIdealOf ⟨y, h_arg_12830⟩).asIdeal := by
    intro i hi j b hij hib
    have h_lt_860 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'h_lt_860)
        = (N[i]'hi).comap H.subschemeι := by simp
    have h_loc_23505 : restrict_ideal_sheaf ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).coordinate_stratum_ideal_1 {b} := by
      have h1 := h_arg_13223 i h_lt_860 b hib
      rw [hE] at h1
      have h2 := restrict_coordinate_ideal h_arg_11171 c' _ {b} h1
      exact restrict_coordinate_ideal h_arg_6869 (c'.exists_algebraically_closed_lift h_arg_11171) _ {b} h2
    have h_loc_18448 : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', h_loc_16376⟩
        = Ideal.span {((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b} := by
      have h := ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).ideal_eq_span_coordinates h_loc_16376 _ {b} h_loc_23505
      simpa using h
    have h_loc_3713 : (N[i]'hi).ideal ⟨U', h_loc_16656⟩
        = Ideal.span {(c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j} := by
      have h := (c.exists_algebraically_closed_lift h_loc_21010).ideal_eq_span_coordinates h_loc_16656 _ {j} (h_loc_18309 i hi j hij)
      simpa using h
    have h_loc_22978 : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j)}
        = Ideal.span {((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b} := by
      rw [← h_loc_18448, h_loc_3089, h_loc_3713, Ideal.map_span, Set.image_singleton]
    refine ⟨exists_unit_mul_coordinate (H.subschemeι ≫ p) h_loc_16376
      ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869) b _ h_loc_22978, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← h_loc_18448]
    exact ideal_le_prime_of_mem_support _ h_loc_16376 h_arg_12830 (h_loc_4338 i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (h_lt_792 : Γ(P, U'))
      (h_arg_644 : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom h_lt_792
          = (h_arg_644 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b ∧
      (h_arg_644 = 1 ∨ ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b ∈
        (h_loc_16376.primeIdealOf ⟨y, h_arg_12830⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        h_lt_792 = (c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, wed_100⟩, hmem⟩ := h_loc_11177 i hi j b hij hib
      refine ⟨(c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j, v, wed_100, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' h_loc_14205
      have hii : i' = i := h_loc_1747 i' i hi' hi b h_loc_14205 hib
      subst hii
      have h_loc_15441 : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [h_loc_15441]
    · obtain ⟨h_lt_792, h_le_2436⟩ := h_surj_2 (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b)
      refine ⟨h_lt_792, 1, ?_, Or.inl rfl, ?_⟩
      · rw [h_le_2436]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose exists_diagonalizing_matrix vb h_loc_22682 h_arg_8414 h_arg_10281 using hlift
  obtain ⟨w, hw0, h_lt_517⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = exists_diagonalizing_matrix b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j₀
      else exists_diagonalizing_matrix (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have eva_108 : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j₀
        else exists_diagonalizing_matrix (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = exists_diagonalizing_matrix b
      rw [dif_neg eva_108]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), eva_108⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let h_loc_6986 : Algebra k Γ(P, U') := sections_algebra k p U'
  let h_loc_15196 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.exists_algebraically_closed_lift h_loc_21010).algebra
  have h_loc_11912 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.exists_algebraically_closed_lift h_loc_21010).etale_chart_is_scalar_tower
  have h_loc_22243 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.exists_algebraically_closed_lift h_loc_21010).formally_etale_of_affine_chart h_loc_16656
  let h_loc_21338 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    sections_algebra k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let h_loc_16440 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).algebra
  have h_loc_3187 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).etale_chart_is_scalar_tower
  have h_loc_23583 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).formally_etale_of_affine_chart h_loc_16376
  let h_loc_10458 : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.exists_algebraically_closed_lift h_loc_21010).restrict_etale_chart h_loc_16656 H {j₀} h_loc_6478).algebra
  have h_loc_13019 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.exists_algebraically_closed_lift h_loc_21010).restrict_etale_chart h_loc_16656 H {j₀} h_loc_6478).etale_chart_is_scalar_tower
  have h_loc_1274 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.exists_algebraically_closed_lift h_loc_21010).restrict_etale_chart h_loc_16656 H {j₀} h_loc_6478).formally_etale_of_affine_chart h_loc_16376
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have h_loc_13083 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      complement_order_embedding n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact exists_complement_index n {j₀} (by simpa using (ρ b).2)
  choose generator_mem_piece h_loc_12117 using h_loc_13083
  have h_inj_12 : Function.Injective generator_mem_piece := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← h_loc_12117 a, ← h_loc_12117 b, hab]
    exact ρ.injective (Subtype.ext h)
  have h_bij_6 : Function.Bijective generator_mem_piece := by
    refine (Fintype.bijective_iff_injective_and_card generator_mem_piece).mpr ⟨h_inj_12, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have h_loc_2985 : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = PolynomialGeometry.coordinate_derivation_2 k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (generator_mem_piece a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := smooth_hypersurface_coordinates h_loc_16656 (c.exists_algebraically_closed_lift h_loc_21010) H j₀ h_loc_6478 (generator_mem_piece a) r
    rw [h_loc_12117 a] at h
    exact h
  have dif_105 : IsUnit (Matrix.of fun a b : Fin m =>
      PolynomialGeometry.coordinate_derivation_2 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (generator_mem_piece a))
        (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (generator_mem_piece t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective generator_mem_piece h_bij_6).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, h_arg_7416⟩ := hτ
    have h1 : IsUnit (((PolynomialGeometry.kaehler_differential_basis k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((PolynomialGeometry.kaehler_differential_basis k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            PolynomialGeometry.coordinate_derivation_2 k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (generator_mem_piece a))
              (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          PolynomialGeometry.coordinate_derivation_2 k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (generator_mem_piece a))
            (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        PolynomialGeometry.kaehler_basis_eq_differential, h_arg_7416,
        ← PolynomialGeometry.partial_eq_differential_coordinate,
        ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).etale_coordinate_ulift t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, h_arg_8967⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, h_arg_8967] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, h_arg_8967] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [h_arg_8967, h_arg_8967] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, h_loc_13708⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact h_arg_8967 b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.exists_algebraically_closed_lift h_loc_21010).etale_coordinate_ulift j₀]
    exact PolynomialGeometry.coordinate_derivation_generator k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (exists_diagonalizing_matrix b) := by
    ext a b
    show PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (exists_diagonalizing_matrix b)
    rw [h_loc_13708 a, h_loc_13708 b, h_lt_517 b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (exists_diagonalizing_matrix b)).det := by
    rw [det_eq_complementary_minor e _ hcol]
    exact congrArg Matrix.det hsub
  have h_loc_20896 := jacobian_det_map_units (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => PolynomialGeometry.coordinate_derivation_2 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (generator_mem_piece a)))
    h_loc_2985 exists_diagonalizing_matrix vb (fun b => ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b) h_loc_22682
    (h_loc_16376.primeIdealOf ⟨y, h_arg_12830⟩).asIdeal
    (h_loc_16376.primeIdealOf ⟨y, h_arg_12830⟩).isPrime.ne_top h_arg_8414 dif_105
  have h_loc_2247 : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (h_loc_16656.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal := by
    rw [hM, h_loc_6779]
    exact h_loc_20896
  have h_loc_2822 : ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (h_loc_16656.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal := by
    rw [etale_coordinate_derivations_1 k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact h_loc_2247
  obtain ⟨V', h_loc_8681, h_arg_10921, h_mem_206, c₃, hc₃⟩ :=
    local_coordinate_sections h_loc_16656
      (c.exists_algebraically_closed_lift h_loc_21010) h_loc_4638 w h_loc_2822
  have h_le_6060 : V' ≤ U := le_trans h_arg_10921 h_loc_21010
  have h_le_3937 : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => h_arg_10921 ha
  refine ⟨V', h_loc_8681, h_mem_206, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine coordinate_ideal_span_restriction h_loc_8681 c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', h_loc_16656⟩ = Ideal.span {(c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j₀} := by
      have h := (c.exists_algebraically_closed_lift h_loc_21010).ideal_eq_span_coordinates h_loc_16656 H {j₀} h_loc_6478
      simpa using h
    have h2 := ideal_span_restrict H h_loc_16656 h_loc_8681 h_arg_10921 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : restrict_ideal_sheaf (N[i]'hi) U = ⊤ := by simpa using h
    exact restrict_eq_top_of_le _ h_le_6060 h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := h_loc_25139 i hi j hij
    have h_loc_21028 : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have h_loc_4901 : w (ULift.up j) = (c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j := by
      have h1 : w (ULift.up j) = exists_diagonalizing_matrix b := by
        rw [← h_loc_21028]
        exact h_lt_517 b
      rw [h1]
      exact h_arg_10281 b i hi j hij hb
    refine coordinate_ideal_span_restriction h_loc_8681 c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', h_loc_16656⟩ = Ideal.span {(c.exists_algebraically_closed_lift h_loc_21010).exists_geometric_bound_of_generators j} := by
      have h := (c.exists_algebraically_closed_lift h_loc_21010).ideal_eq_span_coordinates h_loc_16656 _ {j} (h_loc_18309 i hi j hij)
      simpa using h
    have h2 := ideal_span_restrict (N[i]'hi) h_loc_16656 h_loc_8681 h_arg_10921 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, h_loc_4901]
  · intro i i' hi hi' j h1 h2
    exact h_loc_23312 i i' hi hi' j h1 h2
  · have h_loc_17505 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', h_loc_16376⟩
        = Ideal.span (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators '' (S' : Set (Fin m))) :=
      ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).ideal_eq_span_coordinates h_loc_16376 Z S' h_loc_12336
    have h_loc_18074 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', affine_preimage_subscheme H h_loc_8681⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE h_le_3937).op).hom ''
            (((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators '' (S' : Set (Fin m)))) :=
      ideal_span_restrict Z h_loc_16376 (affine_preimage_subscheme H h_loc_8681)
        h_le_3937 _ h_loc_17505
    rw [h_loc_18074, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (span_image_eq_of_associated (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.exists_geometric_bound_of_generators ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE h_le_3937).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.exists_algebraically_closed_lift h_arg_11171).exists_algebraically_closed_lift h_arg_6869).exists_geometric_bound_of_generators b) := by
      rw [hc₃ ((ρ b : Fin n)), app_le_restrict_apply H.subschemeι h_arg_10921 h_le_3937, h_lt_517 b,
        h_loc_22682 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE h_le_3937).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end analytic_image_condition_3

theorem boundary_cons_restrict :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      ideal_sheaves_over_field p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        boundary_resolution_condition (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        boundary_resolution_condition p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z int_109
  exact boundary_resolution_of_restriction p H N Z hN int_109
    (boundary_resolution_on_subscheme p H N Z hN int_109)

end SchemeGeometry_7

end
