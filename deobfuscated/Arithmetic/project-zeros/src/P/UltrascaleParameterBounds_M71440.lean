module

public import P.ExistsIntegralAdjointSeparator_M34069
public import P.Eval2PderivSumSmulMap_M00513
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.InverseScaleErrorBounds_M05341

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.complex_period_condition

open Classical

def root_enumeration_certificate_of_multiplicities (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : RootEnumerationCertificate := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def root_enumeration_1 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : RootEnumerationCertificate := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : com_125.FlatUltrafilterModel)

def residue_family_bound {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure UniformModulusBoxApproximation (sc : RationalUltrascale) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : RationalBoxApproximation w sc h η (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) (fun _ : σ₀ => q) D R o ε
  abv : prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def residue_curry_equiv (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def replicate_siegel_family (r : ℕ) {q : ℕ} [NeZero q] (y : Inv_100 w (Box fun _ : σ => q)) :
    Inv_100 w (Box fun _ : σ × Fin (r + 1) => q) :=
  exi_108 (residue_curry_equiv σ r q) (FiniteIndexData.uniform_fibers_of_equiv _)
    (Inv_100.wei_100 fun l : Fin (r + 1) => Inv_100.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def residue_box_family (r : ℕ) {q : ℕ} [NeZero q] (y : Inv_100 w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : Inv_100 w (Box fun _ : σ × Fin (r + 1) => q') :=
  Inv_100.smul (10 * r : ℝ≥0)⁻¹ (siegel_family_average ϖ R fun v => eval2_pderiv_sum_smul_map (fun _ : σ × Fin (r + 1) => q') v 0 (replicate_siegel_family r y))

def root_certificate_sub_const (a : RootEnumerationCertificate) (θ : ℝ≥0) : RootEnumerationCertificate := fun j k => a j k - θ

def rescale_root_certificate (a : RootEnumerationCertificate) (θ : ℝ≥0) : RootEnumerationCertificate := fun j k => min (a j k) θ

def scale_root_enumeration_certificate (c : ℝ≥0) (a : RootEnumerationCertificate) : RootEnumerationCertificate := fun j k => c * a j k

variable (w)

structure RationalBoxApproximation_1 (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → RootEnumerationCertificate) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) where
  y : Inv_100 w (Box fun _ : σ => q)
  rat : cartier_image_condition y R D o
  exists_uniform_weight_power_bound : specialized_height_data y ≤ ν
  mab_100 : ∃ ζ : ∀ α, ResidueCellEstimate w sc q ((a α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
    SquareCornerBounds y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (e * Real.sqrt (Fintype.card σ))
  abv : prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (a α).concatenate_intervals h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, ResidueCellEstimate w sc q₁ ((b α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) →
    Le combine_residue_families_1 y (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 θ) (Inv_100.smul c (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : dist_le_of_observable_family_close y WeightedIrreducibilityBounds h_arg_11968 em

structure UltrascaleParameterBounds (c : ℕ) (Θ : ℝ) (sc : RationalUltrascale) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  log_growth_bound_1 : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  coeff_gap_sub_one : 0 < η
  error_le_inv_two_pow : η ≤ 1 / 10000
  measure_eq_of_bound : 2 ≤ sc.n

def split_box_pair {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, combine_residue_families_1 p.2 d)

structure ModularRootFamilyData (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) where
  y : Inv_100 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : cartier_image_condition y R D o
  exists_uniform_weight_power_bound : specialized_height_data y ≤ ν
  mab_100 : ∃ (h_arg_13010 : ∀ α, ResidueCellEstimate w sc q ((rescale_root_certificate (a α) θ).concatenate_intervals h η))
      (h_arg_11793 : ∀ α, ResidueCellEstimate w sc q₂ ((root_certificate_sub_const (a α) θ).concatenate_intervals h η)),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_13010 α)) ∧ (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11793 α)) ∧
    SquareCornerBounds y (Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100))
      (e * Real.sqrt (Fintype.card σ))
  abv : prime_power_residue_family_condition.siegel_scale_bounds sc (Sum.elim (fun α => (rescale_root_certificate (a α) θ).concatenate_intervals h η) fun α => (root_certificate_sub_const (a α) θ).concatenate_intervals h η)
    (exi_108 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (PrimeLocalAnalysis.uniform_fibers_of_equiv _) y) lo U δ
  upper : ∀ ζ : ∀ α, ResidueCellEstimate w sc q₃ ((b α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    Le split_box_pair y (Inv_100.smul c (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : dist_le_of_observable_family_close y WeightedIrreducibilityBounds h_arg_11968 em

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
