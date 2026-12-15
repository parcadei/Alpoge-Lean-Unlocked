import P.ThetaValueCompatibility_M00962
import P.IntermediateFieldListBound_M58520
import P.ChainOfInjectiveReindexing_M50399

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 NumberField IntermediateField

def algebraic_label_condition {p g : ℕ} [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (y : FiniteRelationWitnesses (Fin g) 9 → Alg_100) : Prop :=
  ∀ a b : FiniteRelationWitnesses (Fin g) 9, ∃ b' t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def padic_coefficient_condition {p g : ℕ} [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (θ : is_dependent_over_set.auxiliary_index_type (Fin g) → Alg_100) (a₀ : is_dependent_over_set.auxiliary_index_type (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def abelian_variety_condition_3 {K : Equ_100} (A : Abe_100 K) : Prop := ∀ e g (F : Com_100 A e g), ∃ k, ∃ X : SeparatingFormFamily g k _ _, F.Isc_100 X

structure The_100.ThetaTableReduction {g k m : ℕ} (c : The_100 g k m) (K : Equ_100) (δ : Alg_100) : Prop where
  eventual_prime_sum_estimate : ∀ l, AdjointGeneratingTriple.up l = 0 → ∀ a b : FiniteRelationWitnesses (Fin g) (16 * k), (∃ t, AdjointGeneratingTriple.up a = (16 * k / 9) • t) →
    (∃ t, AdjointGeneratingTriple.up b = (16 * k / 9) • t) →
      algebraic_orbit_condition δ (c.table l a) (c.table l '' {b' | ∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, AdjointGeneratingTriple.up l = (16 * extension_degree_bound g k / 3) • (AdjointGeneratingTriple.up a + k • t) →
    ∀ i j, equivariant_coordinate_condition K δ (c.value i l / c.value j l)

def normalized_theta_table_existence (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : Equ_100) [NumberField K] n (A : Abe_100 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → abelian_variety_bound (β n) n A →
    ∃ k m, ∃ c : The_100 (dim A) k m, 9 ∣ k ∧ c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H n) ∧ c.Isw_100 A

def intermediate_field_condition_38 : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  ∃ R : ((Alg_100 × Alg_100) × ℕ) × ℕ × ℕ → List intermediate_field_type, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : The_100 g k m, 9 ∣ k ∧ c.theta_value_entry_nonvanishing ℚ⟮α⟯ n ∧ c.ThetaValueCompatibility ℚ⟮α⟯ (2 * δ) ∧
      c.ThetaTableReduction ℚ⟮α⟯ (3 * δ) ∧ ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A) ∧
    ∀ k m (c : The_100 g k m), 9 ∣ k → c.theta_value_entry_nonvanishing ℚ⟮α⟯ n → c.ThetaValueCompatibility ℚ⟮α⟯ (2 * δ) → c.ThetaTableReduction ℚ⟮α⟯ (3 * δ) →
      c.projective_point_field_condition H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A

end NumberFieldEmbeddings_1
