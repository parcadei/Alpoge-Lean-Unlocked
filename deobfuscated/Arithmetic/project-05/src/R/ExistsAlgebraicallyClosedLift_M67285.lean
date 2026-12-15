import Mathlib
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.MemSupportComapOfMemSupport_M17658
import R.MarkedIdealReductionOfTwoLe_M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

noncomputable def comap_subscheme_morphism {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem comap_subscheme_morphism_comp {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    comap_subscheme_morphism f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [comap_subscheme_morphism]

theorem comap_subscheme_morphism_comp_assoc {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    comap_subscheme_morphism f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, comap_subscheme_morphism_comp, Category.assoc]

structure IdealRestrictionRules (k : Type u) [Field k] : Prop where
  open_immersion_ideal_condition :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      is_admissible_center J → is_admissible_center (J.comap f)
  open_immersion_ideal_condition_1 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (comap_subscheme_morphism f D)
  open_immersion_compatibility :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      ideal_sheaf_over_field_condition p D → ideal_sheaf_over_field_condition (f ≫ p) (D.comap f)

private theorem support_comap_eq_preimage_3 {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem preimage_comp_base {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem preimage_eq_of_comm_sq {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← preimage_comp_base, ← preimage_comp_base, e]

private theorem marked_ideal_transform_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {h_arg_1738 h_arg_2341 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : MarkedIdealTransform A p₁ I₁ m h_arg_1738 Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : h_arg_1738 = h_arg_2341)
    (int_109 : Z₁ = Z₂) : MarkedIdealTransform A p₂ I₂ m h_arg_2341 Z₂ := by
  subst hp; subst hI; subst hM; subst int_109; exact h

private theorem marked_reduction_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {h_arg_1738 h_arg_2341 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : MarkedIdealReduction A p₁ N₁ μ h_arg_1738 Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : h_arg_1738 = h_arg_2341)
    (int_109 : Z₁ = Z₂) : MarkedIdealReduction A p₂ N₂ μ h_arg_2341 Z₂ := by
  subst hp; subst hN; subst hM; subst int_109; exact h

private def admissible_center_1 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    MarkedIdealTransform V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def center_locus_condition {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    MarkedIdealReduction V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem transform_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    admissible_center_1 W p I m Mem Z := by
  intro V f _hf
  refine MarkedIdealTransform.h_arg_5733 ?_
  rw [support_comap_eq_preimage_3]
  exact Set.preimage_mono h

private theorem reduction_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    center_locus_condition W p N μ Mem Z := by
  intro V f _hf
  refine MarkedIdealReduction.h_arg_5733 ?_
  rw [support_comap_eq_preimage_3]
  exact Set.preimage_mono h

private theorem transform_of_two_le_mark {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : admissible_center_1 W p I m Mem Z := by
  intro V f _hf
  exact MarkedIdealTransform.fil_101 hm

private theorem reduction_of_two_le_mark {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h_loc_24055 : 2 ≤ μ) : center_locus_condition W p N μ Mem Z := by
  intro V f _hf
  exact MarkedIdealReduction.fil_101 h_loc_24055

private theorem transform_of_ideal_factorization {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (h_loc_24055 : m ≤ μ)
    (int_109 : ((Z.support : Set ↥W)) ⊆ order_at_least_locus N μ) (ih : center_locus_condition W p N μ Mem Z) :
    admissible_center_1 W p I m Mem Z := by
  intro V f hf
  refine MarkedIdealTransform.h_arg_4084 (M.comap f) (N.comap f) μ ?_ ?_ h_loc_24055 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  · rw [support_comap_eq_preimage_3]
    exact Set.preimage_mono hM
  · rw [support_comap_eq_preimage_3]
    intro y hy
    rw [mem_order_at_least_locus]
    exact le_trans ((mem_order_at_least_locus N μ (f.base y)).mp (int_109 hy))
      (order_le_comap_order f N y)

private theorem transform_of_local_charts {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      admissible_center_1 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    admissible_center_1 W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage_3] at h1
    exact h1
  refine MarkedIdealTransform.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine marked_ideal_transform_congr (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact preimage_eq_of_comm_sq e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem reduction_of_local_charts {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      center_locus_condition (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    center_locus_condition W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage_3] at h1
    exact h1
  refine MarkedIdealReduction.x_loc_6 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine marked_reduction_congr (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact preimage_eq_of_comm_sq e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem local_ideal_condition_pullback {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (centralizes_rational_vector : U'.toScheme.IdealSheafData)
    (h : ideal_sheaf_over_field_condition (U'.ι ≫ p) centralizes_rational_vector) :
    ideal_sheaf_over_field_condition ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (centralizes_rational_vector.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := combine_arithmetic_bounds.open_immersion_compatibility (f ∣_ U') (U'.ι ≫ p) centralizes_rational_vector h
  have finite_prime_condition_of_max_valuation_diff : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [finite_prime_condition_of_max_valuation_diff] at h2

private theorem restricted_comap_support_subset {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (centralizes_rational_vector : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((centralizes_rational_vector.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((centralizes_rational_vector.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have integral_polynomial_hypothesis_of_aux_conditions : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [integral_polynomial_hypothesis_of_aux_conditions, support_comap_eq_preimage_3 (f ∣_ U') (K.comap U'.ι), support_comap_eq_preimage_3 (f ∣_ U') centralizes_rational_vector]
  exact Set.preimage_mono h

private theorem open_support_preimage_pullback {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (centralizes_rational_vector : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑centralizes_rational_vector.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(centralizes_rational_vector.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have integral_polynomial_hypothesis_of_aux_conditions : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [integral_polynomial_hypothesis_of_aux_conditions, support_comap_eq_preimage_3 (f ∣_ U') (K.comap U'.ι),
    preimage_eq_of_comm_sq (comap_subscheme_morphism_comp (f ∣_ U') centralizes_rational_vector).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector).base.hom.continuous

private theorem admissible_center_restriction {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (centralizes_rational_vector : U'.toScheme.IdealSheafData) (ControlledLocalParameters : centralizes_rational_vector.subscheme.IdealSheafData)
    (h : is_admissible_center ControlledLocalParameters) :
    is_admissible_center (ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector)) := by
  have : IsOpenImmersion (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) :=
    combine_arithmetic_bounds.open_immersion_ideal_condition_1 (f ∣_ U') centralizes_rational_vector
  exact combine_arithmetic_bounds.open_immersion_ideal_condition (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ControlledLocalParameters h

private theorem subscheme_image_restriction {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (centralizes_rational_vector : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (ControlledLocalParameters : centralizes_rational_vector.subscheme.IdealSheafData)
    (h : ∀ x : ↥centralizes_rational_vector.subscheme, (centralizes_rational_vector.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : centralizes_rational_vector.subscheme.Opens, x ∈ V₀ ∧
        ControlledLocalParameters.comap V₀.ι = ((N.comap U'.ι).comap centralizes_rational_vector.subschemeι).comap V₀.ι)
    (x : ↥(centralizes_rational_vector.comap (f ∣_ U')).subscheme)
    (hx : ((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (centralizes_rational_vector.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (centralizes_rational_vector.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector ≫ centralizes_rational_vector.subschemeι
      = (centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_morphism_comp ..
  have spe_100 : comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector ≫ centralizes_rational_vector.subschemeι ≫ U'.ι
      = (centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_loc_102 : (centralizes_rational_vector.subschemeι ≫ U'.ι).base ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector).base x)
      = f.base (((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (centralizes_rational_vector.comap (f ∣_ U')).subscheme ⟶ W => t.base x) spe_100
  have hx' : (centralizes_rational_vector.subschemeι ≫ U'.ι).base ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← h_loc_102]
    exact hmem
  obtain ⟨V₀, h_arg_3436, h_ne_zero_1096⟩ := h _ hx'
  refine ⟨(comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ⁻¹ᵁ V₀, h_arg_3436, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ∣_ V₀)) h_ne_zero_1096
  have h_loc_14860 : ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ⁻¹ᵁ V₀).ι ≫ comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector
      = ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have differential_control_of_integrality : ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ⁻¹ᵁ V₀).ι ≫ (centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) ∣_ V₀) ≫ V₀.ι ≫ centralizes_rational_vector.subschemeι ≫ U'.ι := by
    rw [← spe_100, ← Category.assoc, h_loc_14860, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [h_loc_14860, differential_control_of_integrality]
  exact hc

private theorem marked_data_open_immersion_pullback {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (centralizes_rational_vector : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (ControlledLocalParameters : centralizes_rational_vector.subscheme.IdealSheafData)
    (h : admissible_center_1 centralizes_rational_vector.subscheme (centralizes_rational_vector.subschemeι ≫ (U'.ι ≫ p)) ControlledLocalParameters μ
      (⇑(centralizes_rational_vector.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap centralizes_rational_vector.subschemeι)) :
    MarkedIdealTransform (centralizes_rational_vector.comap (f ∣_ U')).subscheme
      ((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector)) μ
      (⇑((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (centralizes_rational_vector.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) :=
    combine_arithmetic_bounds.open_immersion_ideal_condition_1 (f ∣_ U') centralizes_rational_vector
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector ≫ centralizes_rational_vector.subschemeι
      = (centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_morphism_comp ..
  have spe_100 : comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector ≫ centralizes_rational_vector.subschemeι ≫ U'.ι
      = (centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_loc_11365 : comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector ≫ (centralizes_rational_vector.subschemeι ≫ U'.ι)
      = ((centralizes_rational_vector.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact spe_100
  refine marked_ideal_transform_congr (h _ (comap_subscheme_morphism (f ∣_ U') centralizes_rational_vector) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (centralizes_rational_vector.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) spe_100
    simpa only [Category.assoc] using h5
  · exact preimage_eq_of_comm_sq h_loc_11365 Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [spe_100]

private theorem transform_of_local_reductions {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_over_field_condition ((U z hz).ι ≫ p) (H z hz))
    (h_loc_1383 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (h_arg_3038 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_arg_14573 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (h_arg_14132 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
    (h_mem_581 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = some ControlledLocalParameters → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          ControlledLocalParameters.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = some ControlledLocalParameters →
      admissible_center_1 (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) ControlledLocalParameters μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    center_locus_condition W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage_3] at h1
    exact h1
  refine MarkedIdealReduction.ten_variable_degree_induction (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => local_ideal_condition_pullback combine_arithmetic_bounds f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => restricted_comap_support_subset f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (h_loc_1383 _ _))
    (fun y hy => restricted_comap_support_subset f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_arg_3038 _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun ControlledLocalParameters =>
      ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have h_exists_25 : J (f.base y) (hsup y hy) = none := by
      cases blo_104 : J (f.base y) (hsup y hy) with
      | none => rfl
      | some ControlledLocalParameters =>
          rw [blo_104] at hnone
          simp at hnone
    exact open_support_preimage_pullback f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_arg_14573 _ _ h_exists_25)
  · intro y hy h_arg_4377 hsome
    cases blo_104 : J (f.base y) (hsup y hy) with
    | none =>
        rw [blo_104] at hsome
        simp at hsome
    | some ControlledLocalParameters =>
        rw [blo_104] at hsome
        have h_loc_7022 : ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_arg_4377 := Option.some.inj hsome
        subst h_loc_7022
        exact admissible_center_restriction combine_arithmetic_bounds f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) ControlledLocalParameters (h_arg_14132 _ _ ControlledLocalParameters blo_104)
  · intro y hy h_arg_4377 hsome x hx
    cases blo_104 : J (f.base y) (hsup y hy) with
    | none =>
        rw [blo_104] at hsome
        simp at hsome
    | some ControlledLocalParameters =>
        rw [blo_104] at hsome
        have h_loc_7022 : ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_arg_4377 := Option.some.inj hsome
        subst h_loc_7022
        exact subscheme_image_restriction f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem ControlledLocalParameters
          (h_mem_581 _ _ ControlledLocalParameters blo_104) x hx
  · intro y hy h_arg_4377 hsome
    cases blo_104 : J (f.base y) (hsup y hy) with
    | none =>
        rw [blo_104] at hsome
        simp at hsome
    | some ControlledLocalParameters =>
        rw [blo_104] at hsome
        have h_loc_7022 : ControlledLocalParameters.comap (comap_subscheme_morphism (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_arg_4377 := Option.some.inj hsome
        subst h_loc_7022
        exact marked_data_open_immersion_pullback combine_arithmetic_bounds f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          ControlledLocalParameters (ih _ _ ControlledLocalParameters blo_104)

private theorem ideal_condition_of_marked_transform {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) :
    admissible_center_1 W p I m Mem Z :=
  MarkedIdealTransform.rec (motive_1 := fun W p I m Mem Z _ => admissible_center_1 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => center_locus_condition W p N μ Mem Z)
    (fun h => transform_of_support_subset h)
    (fun hm => transform_of_two_le_mark hm)
    (fun M N μ hI hM h_loc_24055 int_109 _ ih => transform_of_ideal_factorization M N μ hI hM h_loc_24055 int_109 ih)
    (fun U hU _ ih => transform_of_local_charts U hU ih)
    (fun h => reduction_of_support_subset h)
    (fun h_loc_24055 => reduction_of_two_le_mark h_loc_24055)
    (fun U hU _ ih => reduction_of_local_charts U hU ih)
    (fun U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 _ ih =>
      transform_of_local_reductions combine_arithmetic_bounds U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 ih)
    h

private theorem ideal_condition_of_marked_reduction {k : Type u} [Field k] (combine_arithmetic_bounds : IdealRestrictionRules k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealReduction W p N μ Mem Z) :
    center_locus_condition W p N μ Mem Z :=
  MarkedIdealReduction.rec (motive_1 := fun W p I m Mem Z _ => admissible_center_1 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => center_locus_condition W p N μ Mem Z)
    (fun h => transform_of_support_subset h)
    (fun hm => transform_of_two_le_mark hm)
    (fun M N μ hI hM h_loc_24055 int_109 _ ih => transform_of_ideal_factorization M N μ hI hM h_loc_24055 int_109 ih)
    (fun U hU _ ih => transform_of_local_charts U hU ih)
    (fun h => reduction_of_support_subset h)
    (fun h_loc_24055 => reduction_of_two_le_mark h_loc_24055)
    (fun U hU _ ih => reduction_of_local_charts U hU ih)
    (fun U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 _ ih =>
      transform_of_local_reductions combine_arithmetic_bounds U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 ih)
    h

theorem MarkedIdealTransform.marked_transform_pullback {k : Type u} [Field k]
    (combine_arithmetic_bounds : IdealRestrictionRules k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    MarkedIdealTransform V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  ideal_condition_of_marked_transform combine_arithmetic_bounds h V f inferInstance

theorem MarkedIdealReduction.marked_transform_pullback {k : Type u} [Field k]
    (combine_arithmetic_bounds : IdealRestrictionRules k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealReduction W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    MarkedIdealReduction V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  ideal_condition_of_marked_reduction combine_arithmetic_bounds h V f inferInstance

theorem MarkedIdealTransform.exists_algebraically_closed_lift {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z)
    (combine_arithmetic_bounds : IdealRestrictionRules k) (U : W.Opens) :
    MarkedIdealTransform U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.marked_transform_pullback combine_arithmetic_bounds U.ι

theorem MarkedIdealReduction.exists_algebraically_closed_lift {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealReduction W p N μ Mem Z)
    (combine_arithmetic_bounds : IdealRestrictionRules k) (U : W.Opens) :
    MarkedIdealReduction U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.marked_transform_pullback combine_arithmetic_bounds U.ι

end SchemeGeometry_7
