module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

def relative_degree_bound_3 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def lattice_fourth_power_sum_by_cosets : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def number_field_extension_condition_125 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def number_field_extension_condition_12 : Prop := relative_degree_bound_3 → lattice_fourth_power_sum_by_cosets → number_field_extension_condition_125

def relative_degree_condition_1 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (finset_spec ν₁ α β : ℤ), p.Prime → finset_spec * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (finset_spec * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(finset_spec : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def period_ratio_lattice_norm_bounds : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (finset_spec ν₁ : ℤ), WeightedLatticeBasis Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    finset_spec.natAbs ≤ M → ν₁.natAbs ≤ M → (finset_spec ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(finset_spec : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(finset_spec : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def bounded_representative_same_line_stabilizer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ finset_spec ν₁ α β : ℤ, finset_spec * β - ν₁ * α = 1 ∧
      max finset_spec.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(finset_spec : ZMod p), ν₁] ≠ 0 ∧
      residue_matrix_fiber ![(finset_spec : ZMod p), ν₁] = residue_matrix_fiber (fun i => (ν i : ZMod p))

def subfield_embedding_condition_1 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (finset_spec ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((finset_spec * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (torsion_period_value Λ ![(α : ZMod 2), β] (t • ![(finset_spec : ZMod p), ν₁]))

def relative_trace_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → period_pair_residue_matrix_condition L j Λ (residue_matrix_fiber ν) →
      ∃ γ : L, ((γ : Algebraic_1) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (torsion_period_value Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def intermediate_field_extension_condition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → WeightedLatticeBasis Λ →
    period_pair_residue_matrix_condition L j Λ (residue_matrix_fiber ν) →
    ((γ : Algebraic_1) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (torsion_period_value Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : Algebraic_1) : ℂ)‖

def field_compositum_condition_2 : Prop := weierstrass_height_condition_3 → intermediate_field_extension_condition_6

def dedekind_local_bound_condition : Prop := ∀ (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L), 0 ≤ ht j

def relative_norm_condition_1 : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → eval_weighted_homogeneous_scale d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ eval_weighted_homogeneous_scale d h p

def intermediate_field_arithmetic_condition_3 : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → eval_weighted_homogeneous_scale d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * eval_weighted_homogeneous_scale d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + eval_weighted_homogeneous_scale d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (eval_weighted_homogeneous_scale d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
