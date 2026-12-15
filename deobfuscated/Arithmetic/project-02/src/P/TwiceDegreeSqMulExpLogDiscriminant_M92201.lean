import P.AdmissibleVertexLabels_M47063

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm

abbrev level_index_type (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev level_index_1 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def augmented_coordinates_1 (z : ι → R) (U V : Fin s → R) : level_index_type ι s → R := Sum.elim z (Sum.elim U V)

def extend_polynomial_family (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : level_index_1 κ s → MvPolynomial (level_index_type ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def sequence_windows (u : ℕ → ι) (s : ℕ) : ℕ → level_index_type ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def level_weight_1 (τ : ι → ℝ) : level_index_type ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def polynomial_complexity_step (k : ℕ) : ℕ := 8 * k ^ 2

def twice_degree_sq_mul_exp_log_discriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)

def integer_size_condition {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, twice_degree_sq_mul_exp_log_discriminant F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c

def rename_polynomial_variables (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    Pol_101 K (fun _ : ι => n) →ₐ[K] Pol_101 K (fun _ : ι' => n) :=
  rename fun v : RelationTerm (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : RelationTerm (fun _ : ι' => n))

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
