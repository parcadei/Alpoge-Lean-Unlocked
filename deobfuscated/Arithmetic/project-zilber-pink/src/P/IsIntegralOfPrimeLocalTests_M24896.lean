module
public import P.MaxEntryValuationLtInverseBound_M95262

@[expose] public section

open Finset

namespace Ari_102.PolynomialEliminationData
noncomputable section

abbrev determinant_product_equations := ℕ →₀ ℤ
abbrev DifferentialHeightData := AddMonoidAlgebra ℤ determinant_product_equations

def mono (i : ℕ) (p : SignType × ℤ) : DifferentialHeightData := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def tripotent_period_estimate (e : determinant_product_equations) : DifferentialHeightData := AddMonoidAlgebra.single e 1

def norm_sum_le_homogeneous_card (e : determinant_product_equations) : ℤ := e.sum fun _ a => a
def sum_nat_abs_coeff_le (e : determinant_product_equations) : ℕ := e.sum fun _ a => a.natAbs

def isi_100 (D : ℕ) (w : DifferentialHeightData) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((sum_nat_abs_coeff_le e : ℝ) / D)

def LieSupportProjector (lo hi : ℕ) (w : DifferentialHeightData) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def differential_equation_weight (P : determinant_product_equations → Prop) (w : DifferentialHeightData) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-norm_sum_le_homogeneous_card e) else 0
def ev (w : DifferentialHeightData) : ℚ := differential_equation_weight (fun _ => True) w

def determinant_equation_bound (H : ℕ → ℕ) (i : ℕ) (e : determinant_product_equations) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def local_derivation_defect_le (H : ℕ → ℕ) (i : ℕ) (w : DifferentialHeightData) : ℚ := differential_equation_weight (determinant_equation_bound H i) w

def congruent_at_prime (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def height_data_comparison (i : ℕ) (g' g : DifferentialHeightData) : Prop :=
  ∀ P : determinant_product_equations → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, differential_equation_weight P (L * g') = differential_equation_weight P (L * g)

def rational_weight_condition_1 (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure MonomialParameters where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev finite_support_data := Option Bool

open Classical in
structure IndicatorDecomposition (D i : ℕ) (p : MonomialParameters) (I : Prop) (g : finite_support_data → DifferentialHeightData) : Prop where
  f670928 : ∀ s, LieSupportProjector i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : rational_weight_condition_1 (-p.b) (ev (g (some false)))
  div : rational_weight_condition_1 p.ζ (ev (g (some true)))
  norm : ∀ s, isi_100 D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  chain_degree_pos : 0 < D

def Frame.Flat (DifferentialGeneratingSystem : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ DifferentialGeneratingSystem.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → DifferentialGeneratingSystem.H j = h
lemma Frame.Flat.fg_adjoin_and_is_transcendence_basis {DifferentialGeneratingSystem : Frame} {i i' h j j' : ℕ} (H : DifferentialGeneratingSystem.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    DifferentialGeneratingSystem.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def MonomialParameters.AuxiliarySizeBounds (p : MonomialParameters) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def weighted_order_ideal {X Y : Type} (n : ℝ) (T : X → Y → DifferentialHeightData) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → DifferentialHeightData) (B : M → Y → DifferentialHeightData), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end Ari_102.PolynomialEliminationData
