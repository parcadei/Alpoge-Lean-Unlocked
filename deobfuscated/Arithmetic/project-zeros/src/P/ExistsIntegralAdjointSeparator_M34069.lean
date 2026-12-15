module

public import P.RationalBoxApproximation_M51188

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

def exists_integral_adjoint_separator (r i : ℕ) : RootEnumerationCertificate := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def root_enumeration_certificate_at_scale_1 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : RootEnumerationCertificate := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then exists_integral_adjoint_separator r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def scale_index_condition (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def admissible_scale_index (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev indexed_configuration (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def induced_integer_profile {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : indexed_configuration n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def root_enumeration (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : RootEnumerationCertificate := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev finite_family_index (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (indexed_configuration m r Λ × Fin N₁) × Fin (r + 1)

def root_enumeration_of_index {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : finite_family_index m r Λ N₁) : RootEnumerationCertificate :=
  root_enumeration r (induced_integer_profile f α.1.1) α.2

def indexed_family_weight (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : finite_family_index m r Λ N₁, RootEnumerationCertificate.wt (root_enumeration_of_index f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : com_125.FlatUltrafilterModel)

structure RootScaleBounds (sc : RationalUltrascale) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  le_mul_successive_sub : ∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)
  bound_eq : ∀ α j k, h_loc_23096 α j k ≤ root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k
  index_compatibility : ∀ α j k, ¬ admissible_scale_index η k → h_loc_23096 α j k = 0
  index_eq_1 : ∀ α j k, scale_index_condition η β k → h_loc_23096 α j k = exists_integral_adjoint_separator r α.2 j k
  y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)
  rat : cartier_image_condition y R D o
  exists_uniform_weight_power_bound : specialized_height_data y ≤ ν
  abv : prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (h_loc_23096 α).concatenate_intervals h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc q₁ ((root_enumeration_certificate_at_scale_1 r η k₀ α.2).concatenate_intervals h η),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) →
      Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : dist_le_of_observable_family_close y S Λ e
  family_eq : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
