module
public import P.ModularExpansionCondition_M70882

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev residue_ring_mod_nat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev prime_residue_space_2 (p : ℕ) := residue_ring_mod_nat p → ℤ → residue_ring_mod_nat p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def prime_subring_element (p : ℕ) [Fact p.Prime] : prime_complex_subring p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def prime_residue_element (a : ℤ) (b : ZMod p) (d : ℤ) : residue_ring_mod_nat p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def residue_character_sum (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (prime_residue_element a b d)

noncomputable def residue_kernel_1 (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ residue_character_sum c ψ a b d

noncomputable def modular_pair_value (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def residue_theta_value (k : Fin 2) (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then prime_residue_element (x.1 + 1 : ℕ) x.2 0
      else prime_residue_element 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def residue_component_value (k : Fin 2) (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * residue_character_sum c ψ a b d

noncomputable def residue_kernel (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-residue_component_value 0 c ψ m₀) * qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) *
    residue_kernel_1 c ψ m₀ τ₁ τ₂ * Complex.exp (modular_pair_value c ψ τ₁ τ₂)

noncomputable def modular_kernel (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) * residue_kernel_1 c ψ m₀ τ₁ τ₂ *
    Complex.exp (modular_pair_value c ψ τ₁ τ₂ + residue_theta_value 0 c ψ τ₁)

noncomputable def residue_modular_function (k : Fin 2) (ψ : residue_ring_mod_nat p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def prime_residue_index (ψ : residue_ring_mod_nat p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def residue_integer_value (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def two_variable_modular_kernel (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * residue_kernel c ψ m₀ τ₁ τ₂ ^ 24 *
    (residue_modular_function 0 ψ τ₁ * residue_modular_function 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀

def paired_residue_value (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((prime_residue_index ψ : ℤ) + p) - 24 * residue_component_value 0 c ψ m₀

def residue_pair_coefficient (k : Fin 2) (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ N₀ : ℕ) : ℤ :=
  24 * residue_component_value k c ψ m₀ - N₀ * ((prime_residue_index ψ : ℤ) - p) - p * residue_integer_value c ψ m₀

noncomputable def local_bivariate_series (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (prime_complex_subring p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (prime_subring_element p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * residue_character_sum c ψ a b d).toNat

noncomputable def transform_residue_function (F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ) (ψ Y : residue_ring_mod_nat p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def represents_bivariate_expansion (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (prime_complex_subring p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : prime_complex_subring p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def polynomial_coefficient_product (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def matrix_residue_weight_1 (c : prime_residue_space_2 p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t), polynomial_coefficient_product c ψ Y.adjugate

structure PrimeKernelExpansionData (c : prime_residue_space_2 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ) (m : residue_ring_mod_nat p → Fin r → Fin r → prime_complex_subring p)
    (R : residue_ring_mod_nat p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, has_fourier_expansion_2 p A (b i) fun k => β i k
  modular_reindex : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : prime_complex_subring p ≃+* prime_complex_subring p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  filtration_transport_of_isometry : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  filtered_independent_frame : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, is_matrix_lift ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : prime_complex_subring p) (G : MvPowerSeries (Fin 2) (prime_complex_subring p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
    R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂
  pole_eq_reduction_inv : ∀ ψ, ψ.det = t → A = (residue_pair_coefficient 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (prime_complex_subring p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * local_bivariate_series c ψ m₀)

end Corollaries_1
