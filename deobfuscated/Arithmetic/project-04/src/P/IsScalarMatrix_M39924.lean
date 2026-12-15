module
public import P.NumberFieldBoundParameters_M94702
public import P.ModularTorsionCoordinate_M25666
public import P.WeierstrassDegreeBound_M35681

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def weierstrass_bound_spec (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W →
    p.Prime → B (finrank ℚ F) < p → mod_prime_surjectivity W p

def elliptic_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : weierstrass_representation_space W) (m : ℕ),
    W.Δ ≠ 0 → weierstrass_curve_condition_1 W → finrank ℚ F ≤ m → (∀ σ, galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def weierstrass_field_generator_condition {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ weierstrass_curve_condition_1 W ∧ IntermediateField.adjoin ℚ {jInv_1 W} = ⊤ ∧ weierstrass_reduction_condition_at_nat W p

def weierstrass_local_condition_5 : Prop :=
  ∀ B, elliptic_bound_condition B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → weierstrass_curve_condition_1 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ mod_prime_surjectivity W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ weierstrass_field_generator_condition V p

def dedekind_weierstrass_reduction : Prop :=
  torsion_basis_product_formula → serre_uniformity_statement → serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → weierstrass_local_condition_5

def weierstrass_invariant_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (naturalRadical_1 (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def dedekind_weierstrass_hypothesis : Prop :=
  ∀ B, elliptic_bound_condition B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    weierstrass_field_generator_condition W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (naturalRadical_1 (discr F).natAbs) ≤ log (6 * p) + d * arithmetic_height (jInv_1 W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def weierstrass_dedekind_condition_6 : Prop :=
  weierstrass_local_condition_5 → weierstrass_invariant_condition → dedekind_weierstrass_hypothesis → weierstrass_dedekind_condition → elliptic_period_condition →
    weierstrass_conductor_bound (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      weierstrass_reduction_condition_at_nat W p →
        ¬ mod_prime_surjectivity W p ∧ arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ EtaleSolution d (1 / 6) (A d)) → elliptic_bound_condition B →
      weierstrass_bound_spec fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def residue_matrix_period_condition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, PrescribedLocalFactors X τ₁ τ₂ → ideal_relation_condition ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def matrix_kernel_condition (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → residue_matrix_period_condition ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def exists_reduction_lift_with_matrix_kernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, CompatibleReductionLift t N A r b β n m R ∧ matrix_kernel_condition t R

def weierstrass_scaling_condition_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = modular_discriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = modular_torsion_coordinate k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → residue_matrix_period_condition ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w (j 0) ∧ 0 < g w ∧ g w ≤ finite_place_order w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < finite_place_order w (j 0 - c) → g w ≤ finite_place_order w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def weierstrass_reduction_condition_8 : Prop := exists_reduction_lift_with_matrix_kernel → weierstrass_scaling_condition_1

def is_scalar_matrix (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def weierstrass_lattice_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), zmod_two_by_two_matrix_condition J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ is_scalar_matrix φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ is_scalar_matrix α → 1 ≤ m → m ≤ d → is_scalar_matrix (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  exists_galois_extension_of_solution : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_discriminant (τ a)
  map_torsion_coordinate_2 : ∀ a k v, ι (ξ a k v) = modular_torsion_coordinate k p v (τ a)
  weierstrass_properties_1 : ∀ a, zmod_two_by_two_matrix_condition (J a)
  rep_apply_of_differential_action : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  galois_twisted_commutation : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def frame_nonempty_of_pos : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    weierstrass_field_generator_condition W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def bounded_power_torsion_matrix_condition : Prop :=
  ∀ B, elliptic_bound_condition B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    weierstrass_field_generator_condition W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, PrescribedLocalFactors X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, PrescribedLocalFactors X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), finite_place_order w (6 * p * M : L) = 0 →
        0 ≤ finite_place_order w (a (jInv_1 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ is_scalar_matrix (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ is_scalar_matrix ((Y.adjugate * f.S s a) ^ (6 * m))

def inertia_moves_embedding_of_dvd_discr : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def weierstrass_local_condition_13 : Prop :=
  frame_nonempty_of_pos → inertia_moves_embedding_of_dvd_discr → bounded_power_torsion_matrix_condition → weierstrass_lattice_condition → weierstrass_scaling_condition_1 → dedekind_weierstrass_hypothesis

end Corollaries_1.SubspaceDegree
