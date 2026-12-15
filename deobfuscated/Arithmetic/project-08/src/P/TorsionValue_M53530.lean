module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def torsion_matrix_condition_4 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def positive_level_constant (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def positive_prime_constant (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def torsion_value {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (positive_level_constant p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (positive_prime_constant p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def torsion_pair_condition {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_representation_space W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, galois_action_on_points W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def representation_coordinate_condition {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_representation_space W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = torsion_point_invariant _ p (T 0) + torsion_point_invariant _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = torsion_point_invariant _ p (T 0) * torsion_point_invariant _ p (T 1)

def torsion_fiber_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_representation_space W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → torsion_pair_condition W p T →
      ∃ x y : F, representation_coordinate_condition W p T x y

def local_weierstrass_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), torsion_basis_condition_1 W p e ∧ (∀ x, ι (f x) = μ ^ k * torsion_coordinate_value κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galois_action_on_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (torsion_point_invariant _ p (e a)) = torsion_value τ a

def weierstrass_local_estimate : Prop :=
  modular_form_conjugation_condition → elliptic_reduction_condition_2 → weierstrass_character_condition_1 → serre_uniformity_question_1 → torsion_basis_product_formula → weierstrass_representation_uniformity_condition →
    local_weierstrass_condition_3

def elliptic_torsion_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → weierstrass_representation_space W), W.Δ ≠ 0 → weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k →
    modular_weight_condition_1 n κ → representation_condition ρ → torsion_pair_condition W p T →
      elliptic_prime_power_condition W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (torsion_point_invariant _ p (T 0)) = torsion_value τ a ∧ ι (torsion_point_invariant _ p (T 1)) = torsion_value τ b ∧
          representation_transform ρ J (period_coordinate_value κ τ) = 0

def elliptic_representation_condition : Prop :=
  weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 → local_weierstrass_condition_3 → elliptic_torsion_condition_3

def local_torsion_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → weierstrass_degree_bound_1 ≤ p →
    torsion_matrix_condition_4 J → J 1 0 ≠ 0 → s ⊆ special_linear_fiber J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def dedekind_weierstrass_hypothesis_1 : Prop := dedekind_weierstrass_condition → local_torsion_condition

def elliptic_valuation_condition : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ →
    representation_condition ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    vojta_estimate_condition (φ W.c₄) (φ W.c₆) τ μ → φ x = torsion_value τ a + torsion_value τ b →
    φ y = torsion_value τ a * torsion_value τ b → 1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → representation_transform ρ J (period_coordinate_value κ τ) ≠ 0

def elliptic_image_condition : Prop :=
  local_torsion_condition → weierstrass_character_condition_1 → valuation_point_condition → serre_uniformity_question_1 → weierstrass_representation_uniformity_condition → torsion_invariant_abs_value_dichotomy →
    elliptic_valuation_condition

def torsion_action_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_representation_space W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    torsion_pair_condition W p T → representation_coordinate_condition W p T x y → 1 < w.valuation F (jInv_1 W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def elliptic_reduction_hypothesis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def torsion_orbit_condition_1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    weierstrass_degree_bound_1 ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → modular_weight_condition_1 n κ → representation_condition ρ →
    ρ (-1) * ρ (-1) = 1 → tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → representation_transform ρ J (period_coordinate_value κ τ) ≠ 0

def dedekind_weierstrass_criterion_5 : Prop :=
  elliptic_reduction_hypothesis → weierstrass_uniformity_condition → weierstrass_reduction_condition → torsion_orbit_condition_1

def weierstrass_local_condition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → vojta_estimate_condition c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖torsion_value τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def torsion_matrix_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → vojta_estimate_condition c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖torsion_value τ a‖

def polynomial_condition_over_number_fields_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_representation_space W)
    (x y : F), W.Δ ≠ 0 → p.Prime → weierstrass_degree_bound_1 ≤ p → torsion_pair_condition W p T →
    representation_coordinate_condition W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv_1 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * finite_place_order w (jInv_1 W) ≤ 12 * finite_place_order w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (jInv_1 W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (jInv_1 W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (jInv_1 W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (jInv_1 W) ≤ log p ^ 21

def number_field_polynomial_condition_30 : Prop := serre_uniformity_question_3 → polynomial_condition_over_number_fields_2

def modular_arithmetic_condition_1 : Prop :=
  selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_character_condition_1 → weierstrass_reduction_hypothesis_3 → torsion_fiber_condition → elliptic_torsion_condition_3 →
    elliptic_valuation_condition → torsion_action_condition_1 → torsion_orbit_condition_1 → weierstrass_local_condition_4 →
    torsion_matrix_estimate → polynomial_condition_over_number_fields_2 → j_height_or_prime_power_condition

end Corollaries_1
