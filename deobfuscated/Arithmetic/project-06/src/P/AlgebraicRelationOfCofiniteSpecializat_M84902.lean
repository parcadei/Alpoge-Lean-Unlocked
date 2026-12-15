module

public import P.PowDvdOfMemSupSpan_M37672

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def PairedCoordinateIndices (p : ℕ) : Type := Sub p

abbrev prime_residue_space_2 (p : ℕ) := PairedCoordinateIndices p → ℤ → residue_ring_mod_nat p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (residue_ring_mod_nat p) (PairedCoordinateIndices p) (PairedCoordinateIndices p) := ⟨fun g ψ => aeval_preserves_congruence g 1 ψ⟩
instance : HMul (PairedCoordinateIndices p) (residue_ring_mod_nat p) (PairedCoordinateIndices p) := ⟨fun ψ h => aeval_preserves_congruence 1 h ψ⟩
instance : Finite (PairedCoordinateIndices p) := inferInstanceAs (Finite (Sub p))

def residue_linear_endomorphism : residue_ring_mod_nat p →ₗ[ZMod p] residue_ring_mod_nat p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace PairedCoordinateIndices
def GeneratedFunctionAlgebra (ψ : PairedCoordinateIndices p) (t : ℕ × ℕ) : Prop := PolynomialListBounds t.1 ψ
def uniform_basis_bound_adjugate (ψ : PairedCoordinateIndices p) : PairedCoordinateIndices p := Submodule.map residue_linear_endomorphism ψ
def CoprimeTripleSequence (ψ : Sub p) (X : residue_ring_mod_nat p) : Prop := tensor_subspace_condition ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : PairedCoordinateIndices p} {t : ℕ × ℕ} {g : residue_ring_mod_nat p}

theorem aeval_congruence_comp (g h g' h' : residue_ring_mod_nat p) (U : Sub p) : aeval_preserves_congruence g h (aeval_preserves_congruence g' h' U) = aeval_preserves_congruence (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem one_action_eq (U : Sub p) : aeval_preserves_congruence 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem fiber_sum_eq_sum_indicator (g h : residue_ring_mod_nat p) (ψ : PairedCoordinateIndices p) : g * ψ * h = aeval_preserves_congruence g h ψ := (aeval_congruence_comp _ _ _ _ _).trans (by simp)
@[simp] protected theorem one_mul_paired_coordinates (ψ : PairedCoordinateIndices p) : (1 : residue_ring_mod_nat p) * ψ = ψ := one_action_eq ψ
@[simp] protected theorem paired_mul_one (ψ : PairedCoordinateIndices p) : ψ * (1 : residue_ring_mod_nat p) = ψ := one_action_eq ψ
theorem residue_action_assoc (g h : residue_ring_mod_nat p) (ψ : PairedCoordinateIndices p) : g * (h * ψ) = (g * h) * ψ := (aeval_congruence_comp _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem paired_mul_assoc (g h : residue_ring_mod_nat p) (ψ : PairedCoordinateIndices p) : g * (ψ * h) = g * ψ * h := (aeval_congruence_comp _ _ _ _ _).trans (by simp [fiber_sum_eq_sum_indicator])
theorem paired_action_assoc (g h : residue_ring_mod_nat p) (ψ : PairedCoordinateIndices p) : ψ * g * h = ψ * (g * h) := (aeval_congruence_comp _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem exists_adjoint_in_adjoin (X : residue_ring_mod_nat p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem adjugate_entry_mem (U : Sub p) (X : residue_ring_mod_nat p) : X.adjugate ∈ Submodule.map residue_linear_endomorphism U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← exists_adjoint_in_adjoin X, ← b, exists_adjoint_in_adjoin], fun a => ⟨X, a, rfl⟩⟩
theorem tensor_condition_adjugate_iff (U : Sub p) (X : residue_ring_mod_nat p) : tensor_subspace_condition (Submodule.map residue_linear_endomorphism U) X.adjugate ↔ tensor_subspace_condition U X := by
  have k : ∀ Y, zmod_two_by_two_matrix_pairing X.adjugate (residue_linear_endomorphism Y) = zmod_two_by_two_matrix_pairing X Y := fun Y => by
    simp [matrix_pairing_eq_1, residue_linear_endomorphism, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem finrank_map_adjugate (U : Sub p) : Module.finrank (ZMod p) (Submodule.map residue_linear_endomorphism U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective residue_linear_endomorphism (Function.LeftInverse.injective (f := residue_linear_endomorphism) (g := residue_linear_endomorphism) exists_adjoint_in_adjoin) U).finrank_eq.symm
theorem adjugate_adjugate_1 (ψ : PairedCoordinateIndices p) : ψ.uniform_basis_bound_adjugate.uniform_basis_bound_adjugate = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext exists_adjoint_in_adjoin)).trans
    (Submodule.map_id _))
theorem adjugate_right_action (ψ : PairedCoordinateIndices p) (h : residue_ring_mod_nat p) : (ψ * h).uniform_basis_bound_adjugate = h.adjugate * ψ.uniform_basis_bound_adjugate :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [residue_linear_endomorphism, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem GeneratedFunctionAlgebra.left (h : ψ.GeneratedFunctionAlgebra t) (hg : g.det ≠ 0) : (g * ψ).GeneratedFunctionAlgebra t := H.polynomial_list_bounds_preserved hg (by simp) h
theorem GeneratedFunctionAlgebra.right (h : ψ.GeneratedFunctionAlgebra t) (hg : g.det ≠ 0) : (ψ * g).GeneratedFunctionAlgebra t := H.polynomial_list_bounds_preserved (by simp) hg h
theorem GeneratedFunctionAlgebra.exists_spanning_families_of_power_bound (h : ψ.GeneratedFunctionAlgebra t) : ψ.uniform_basis_bound_adjugate.GeneratedFunctionAlgebra t := ⟨(finrank_map_adjugate _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((tensor_condition_adjugate_iff ψ X.adjugate).1 (by rwa [exists_adjoint_in_adjoin])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (adjugate_entry_mem ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem GeneratedFunctionAlgebra.conj (h : ψ.GeneratedFunctionAlgebra t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : PairedCoordinateIndices p).GeneratedFunctionAlgebra t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end PairedCoordinateIndices

def modular_expansion_condition_1 (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : prime_residue_space_2 p) (F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t →
    (∀ X, has_fourier_expansion_2 p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.uniform_basis_bound_adjugate m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : residue_ring_mod_nat p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : residue_ring_mod_nat p)) m
        ((u : residue_ring_mod_nat p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem modular_expansion_of_residue_fourier {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, PolynomialListBounds i U → ResidueFourierExpansion i y N m₀ c F U) : modular_expansion_condition_1 (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [PairedCoordinateIndices.fiber_sum_eq_sum_indicator]; exact a.move _ _ (by simp) m X, a.adj _ (PairedCoordinateIndices.adjugate_entry_mem U),
      fun u m X => by rw [PairedCoordinateIndices.fiber_sum_eq_sum_indicator]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem wt_nonneg (i y : ℕ) (U : Sub p) (X : residue_ring_mod_nat p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def residue_character_sum (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (prime_residue_element a b d)

noncomputable def residue_kernel_1 (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ residue_character_sum c ψ a b d

noncomputable def modular_pair_value (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def residue_theta_value (k : Fin 2) (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then prime_residue_element (x.1 + 1 : ℕ) x.2 0
      else prime_residue_element 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def residue_component_value (k : Fin 2) (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * residue_character_sum c ψ a b d

noncomputable def residue_kernel (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-residue_component_value 0 c ψ m₀) * qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) *
    residue_kernel_1 c ψ m₀ τ₁ τ₂ * Complex.exp (modular_pair_value c ψ τ₁ τ₂)

noncomputable def modular_kernel (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) * residue_kernel_1 c ψ m₀ τ₁ τ₂ *
    Complex.exp (modular_pair_value c ψ τ₁ τ₂ + residue_theta_value 0 c ψ τ₁)

def projective_representative : Option (ZMod p) → residue_ring_mod_nat p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def torsion_value (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  residue_modular_function 0 (projective_representative l) τ / ModularForm.discriminant τ

def exists_character_of_lie_compatibility (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : residue_ring_mod_nat p :=
  if k = 0 then vecMulVec u (projective_representative l 1) else (vecMulVec u (projective_representative l 1)).adjugate

def algebraic_relation_of_cofinite_specializations (k : Fin 2) (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (exists_character_of_lie_compatibility k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : PairedCoordinateIndices p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, PairedCoordinateIndices.CoprimeTripleSequence ψ (exists_character_of_lie_compatibility k l u) then 10 ^ 6 * N₀ else 0

noncomputable def projective_modular_product (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, torsion_value l τ ^ n l
def projective_residue_sum (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((prime_residue_index (projective_representative l) : ℤ) - p)

noncomputable def paired_modular_sum (k : Fin 2) (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * projective_modular_product (algebraic_relation_of_cofinite_specializations k c ψ + ext k ψ N₀) τ

def residue_integer_value (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def two_variable_modular_kernel (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none) * residue_kernel c ψ m₀ τ₁ τ₂ ^ 24 * (paired_modular_sum 0 c ψ N₀ τ₁ * paired_modular_sum 1 c ψ N₀ τ₂) /
    (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀

def paired_residue_value (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ h_arg_3616 : ℕ) : ℤ :=
  projective_residue_sum (algebraic_relation_of_cofinite_specializations 0 c ψ) - 24 * residue_component_value 0 c ψ m₀

noncomputable def residue_pair_coefficient (k : Fin 2) (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ N₀ : ℕ) : ℤ :=
  24 * residue_component_value k c ψ m₀ - projective_residue_sum (algebraic_relation_of_cofinite_specializations k c ψ + ext k ψ N₀) - p * residue_integer_value c ψ m₀

noncomputable def local_bivariate_series (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (prime_complex_subring p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (prime_subring_element p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * residue_character_sum c ψ a b d).toNat

noncomputable def transform_residue_function (F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ) (ψ : PairedCoordinateIndices p) (Y : residue_ring_mod_nat p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def polynomial_coefficient_product (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure PrimeKernelExpansionData (c : prime_residue_space_2 p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ) (m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p)
    (R : PairedCoordinateIndices p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
    R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂
  valuation_le_of_differential_comparison : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∃ G : MvPowerSeries (Fin 2) (prime_complex_subring p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * local_bivariate_series c ψ m₀)

def valuation_extension_condition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : prime_residue_space_2 p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  modular_expansion_condition_1 t N₀ m₀ c F → (∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, PrimeKernelExpansionData c m₀ N₀ t A r b β n m R
def prime_residue_condition_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : prime_residue_space_2 p) F, 37 ≤ p → t ≠ 0 →
  modular_expansion_condition_1 t N₀ m₀ c F → ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → residue_pair_coefficient 1 c ψ m₀ N₀ = residue_pair_coefficient 0 c ψ.uniform_basis_bound_adjugate m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), residue_pair_coefficient 0 c (g.1 * ψ) m₀ N₀ = residue_pair_coefficient 0 c ψ m₀ N₀

end PrimeValuations.E
