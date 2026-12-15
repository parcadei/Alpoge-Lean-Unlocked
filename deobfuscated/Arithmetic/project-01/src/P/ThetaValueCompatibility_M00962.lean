import P.ThetaValueCompatibility_M72561
import P.ThetaValueTable_M75688

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 NumberField IntermediateField

def algebraic_orbit_condition (δ u : Alg_100) (v : Set Alg_100) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def equivariant_coordinate_condition (K : Equ_100) (δ z : Alg_100) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (γ : compatible_group_actions K),
  ‖ι δ‖ = 1 → padic_automorphism_condition ι 1 γ.1 → γ.1 z = z

structure The_100.ThetaValueCompatibility {g k m : ℕ} (c : The_100 g k m) (K : Equ_100) (δ : Alg_100) : Prop where
  eventual_prime_sum_estimate : ∀ a b : FiniteRelationWitnesses (Fin g) 8, algebraic_orbit_condition δ (c.theta_coefficient a) (c.theta_coefficient '' {b' | ∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, AdjointGeneratingTriple.up l = (4 * extension_degree_bound g k) • (AdjointGeneratingTriple.up a + k • t) →
    ∀ i j, equivariant_coordinate_condition K δ (c.value i l / c.value j l)

def number_field_subextension_condition_3 : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  ∃ R : ((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ → List intermediate_field_type, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : The_100 g k m, c.theta_value_entry_nonvanishing ℚ⟮α⟯ n ∧ c.ThetaValueCompatibility ℚ⟮α⟯ δ ∧
      ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A) ∧
    ∀ k m (c : The_100 g k m), c.theta_value_entry_nonvanishing ℚ⟮α⟯ n → c.ThetaValueCompatibility ℚ⟮α⟯ δ → c.projective_point_field_condition H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A

end NumberFieldEmbeddings_1
