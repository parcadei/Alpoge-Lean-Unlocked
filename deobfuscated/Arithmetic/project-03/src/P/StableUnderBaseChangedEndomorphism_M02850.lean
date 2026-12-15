import P.SmoothModelCondition_M85181
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron_1 w_arith.AbelianHeights_1.Dual Module

abbrev affine_group_type (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev stable_under_base_changed_endomorphism {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : affine_group_type R) : affine_group_type S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def affine_group_element (R : Type) [CommRing R] (r : ℕ) : affine_group_type R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def affine_group_height_predicate (T : affine_group_type k) : Prop :=
  ∃ r, Nonempty (stable_under_base_changed_endomorphism (algebraMap k (AlgebraicClosure k)) T ≅ affine_group_element _ r)

def affine_group_height_condition_1 (G : affine_group_type k) : Prop := ∃ (T : affine_group_type k) (B : AbelianVariety_1 k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), affine_group_height_predicate T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def affine_group_height_condition (G : affine_group_type k) : Prop :=
  ∃ (G₀ : affine_group_type k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ affine_group_height_condition_1 G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety_1 k}

def RelativeSlopeMeasure (𝒩 : SmoothSeparatedModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ stable_under_base_changed_endomorphism (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top

def smooth_model_condition (𝒩 : SmoothSeparatedModel A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), RelativeSlopeMeasure 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    affine_group_height_condition (stable_under_base_changed_endomorphism e (.mk (Over.mk 𝒩.hom)))

def absolute_value_extension_estimate [NumberField k] (m : AffineFunctionFieldModel k A.coordinate_field_of_two_families A.dim) : Set ℝ := {H |
  Eventually_1 k A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ => model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H}

def function_field_height [NumberField k] (m : AffineFunctionFieldModel k A.coordinate_field_of_two_families A.dim) : ℝ := sInf (absolute_value_extension_estimate m)

def exists_unique_group_law : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety_1 k)
  (𝒩 : SmoothSeparatedModel A R), 𝒩.lang_silverman_conjecture → ∃! law, RelativeSlopeMeasure 𝒩 law

def height_conjecture : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K) (𝒩 : SmoothSeparatedModel A (𝓞 K)),
  smooth_model_condition 𝒩 → intermediate_field_valuation_condition_39.smooth_model_condition_1 𝒩

def affine_height_conjecture : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety_1 K) (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim) (b : K →+* L) (A' : AbelianVariety_1 L)
  [Algebra A.coordinate_field_of_two_families A'.coordinate_field_of_two_families], m.Regular_1 →
  IsCompositum_1 b (algebraMap K _) (algebraMap L _) (algebraMap A.coordinate_field_of_two_families A'.coordinate_field_of_two_families) →
    ∀ 𝒢 𝒩 : SmoothSeparatedModel A' (𝓞 L), smooth_model_condition 𝒢 → 𝒩.lang_silverman_conjecture ∨ 𝒩 = 𝒢 →
      ∀ H, model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L A'.coordinate_field_of_two_families)) H ↔ function_field_height m ≤ H

def height_conjecture_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  uniform_height_conjecture C fun _ _ _ _ m H => IsGLB (absolute_value_extension_estimate m) (function_field_height m) ∧ function_field_height m ≤ H

def group_height_conjecture : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety_1 K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim), A.dim = g ∧ (∀ w ∉ S, A.local_reduction_condition_2 w) ∧ m.Regular_1 ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < function_field_height m

def CMFieldProperties_1 : Prop := ∀ (k : Type) [Field k], (∀ r, affine_group_height_condition_1 (affine_group_element k r)) ∧
  ∀ B : AbelianVariety_1 k, affine_group_height_condition_1 (.mk B.toOver)

def branch_index_type : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety_1 K)
  (𝒩 : SmoothSeparatedModel A (𝓞 K)), A.dim = g ∧ 𝒩.lang_silverman_conjecture ∧ smooth_model_condition 𝒩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
