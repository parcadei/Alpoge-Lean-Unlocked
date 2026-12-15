import P.SmoothModelCondition_M85181
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1
open w_arith.AbelianHeights_1.AbelianVariety_1 (sectionValue_1)

abbrev Ground_1 := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : Ground_1} {A : AbelianVariety_1 K} {m r : ℕ}

def point_lies_in_open {R : Type} [CommRing R] {i : K →+* R} (P : A.poi_100 i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure ProjectiveCoordinateCover (A : AbelianVariety_1 K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.poi_100 e) i j k, point_lies_in_open P (U i) → point_lies_in_open P (U j) →
    sectionValue_1 (toMul P).left _ (s j k) = sectionValue_1 (toMul P).left _ (s j i) * sectionValue_1 (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.poi_100 e) j, point_lies_in_open P (U j) → point_lies_in_open Q (U j) →
    (∀ i, sectionValue_1 (toMul P).left _ (s j i) = sectionValue_1 (toMul Q).left _ (s j i)) → P = Q

abbrev cartier_image_condition (A : AbelianVariety_1 K) : Type := A.poi_100 (RingHom.id K)

def module (S : Set (cartier_image_condition A)) : AddSubgroup (cartier_image_condition A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def projective_polynomial_condition (S : Set (cartier_image_condition A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ point_lies_in_open Q O

variable [NumberField K] (c : ProjectiveCoordinateCover A m)

def ProjectiveCoordinateCover.height_1 (P : cartier_image_condition A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue_1 (toMul P).left _ (c.s j i)) / finrank ℚ K

def ProjectiveCoordinateCover.iff_exists_bounded_block_data (P : cartier_image_condition A) : ℝ := limUnder atTop fun n : ℕ => c.height_1 (n • P) / n ^ 2

def ProjectiveCoordinateCover.derivation_frame_base_change (P : Fin r → cartier_image_condition A) : ℝ :=
  (Matrix.of fun i j => (c.iff_exists_bounded_block_data (P i + P j) - c.iff_exists_bounded_block_data (P i) - c.iff_exists_bounded_block_data (P j)) / 2).det

def rooted_direction_relation (A : AbelianVariety_1 K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1 →
    (Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ => model_height_condition ω (smoothMultipliers_1 L' (𝓞 L') (ω.base_change_volume_form L' K')) H) ∧
    ω.lang_silverman_constant ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : SmoothSeparatedModel A (𝓞 K), intermediate_field_valuation_condition_39.smooth_model_condition_1 𝒩 ∨ IsProper 𝒩.hom →
      model_height_condition ω (𝒩.root_relation_subgroup (ω.base_change_volume_form K A.coordinate_field_of_two_families)) H

def box_parametrization_principle (T : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ}, ProjectiveCoordinateCover A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (m : ℕ) (c : ProjectiveCoordinateCover A m), T c (ack 32 (A.dim + finrank ℚ K))

def base_change_lang_silverman_height_condition : Prop := box_parametrization_principle fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, projective_polynomial_condition {P} → rooted_direction_relation A (B * c.iff_exists_bounded_block_data P)

def lang_silverman_conjecture_1 : Prop := box_parametrization_principle fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → rooted_direction_relation A (B * t)

def BoundedSpecialization : Prop := box_parametrization_principle fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.iff_exists_bounded_block_data P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (cartier_image_condition A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.iff_exists_bounded_block_data P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def uniform_lang_silverman : Prop := box_parametrization_principle fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → cartier_image_condition A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.derivation_frame_base_change P ∧ (A.dim ≠ 0 → projective_polynomial_condition (Set.range P) → rooted_direction_relation A ((B * r) ^ r * c.derivation_frame_base_change P))

def dedekind_field_condition : Prop := ∀ (K : Ground_1) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (AbelianVariety_1 K),
  ∀ A : AbelianVariety_1 K, A.dim = g → rooted_direction_relation A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def CMFieldProperties_1 : Prop := (box_parametrization_principle fun c _ => ∀ P, Tendsto (fun n : ℕ => c.height_1 (n • P) / n ^ 2) atTop (nhds (c.iff_exists_bounded_block_data P)) ∧
    ∀ Q, c.iff_exists_bounded_block_data (P + Q) + c.iff_exists_bounded_block_data (P - Q) = 2 * c.iff_exists_bounded_block_data P + 2 * c.iff_exists_bounded_block_data Q) ∧
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), (∃ m, Nonempty (ProjectiveCoordinateCover A m)) ∧
    ∃ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1

end CanonicalHeights_1
