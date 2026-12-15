import P.AdmissibleVertexLabels_M47063

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm

abbrev level_index_type (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev level_index_1 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def augmented_coordinates_1 (z : ι → R) (U V : Fin s → R) : level_index_type ι s → R := Sum.elim z (Sum.elim U V)

def extend_polynomial_family (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : level_index_1 κ s →
    MvPolynomial (level_index_type ι s) R :=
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

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

def homogeneous_specialization_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, twice_degree_sq_mul_exp_log_discriminant F * N w ≤ w u ∧ w u ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * N w

def number_field_polynomial_condition_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ integer_size_condition (u * v) (Real.exp (log_residue_norm u))

def arithmetic_polynomial_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ twice_degree_sq_mul_exp_log_discriminant F * c →
      integer_size_condition x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c ∧
    Real.log (twice_degree_sq_mul_exp_log_discriminant F * c) ≤ log_residue_norm x ∧ log_residue_norm x ≤ Real.log (3 * twice_degree_sq_mul_exp_log_discriminant F * c)

def homogeneous_base_change_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ log_residue_norm u ≤ log_residue_norm U ∧
    lie_hom_of_commutator U ≤ lie_hom_of_commutator u + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧ lie_hom_of_commutator V ≤ lie_hom_of_commutator u + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
    lie_hom_of_commutator M ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ∧ log_residue_norm M ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def mv_polynomial_system_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν' => n)) (r : WittCoordinateLift p κ (Pol_101 K fun _ : ν => n))
    (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 K fun _ : ν => n) (U' : ℕ → φ → Pol_101 K fun _ : ν' => n),
    (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_filtration_1 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : ν' => n) K 1 k' ⊓ weight_filtration_1 p (fun _ : ν' => n) K τ' (γ' j)) →
    (associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ associated_submodule_2 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ associated_submodule_2 p K n k' r') * weight_filtration_1 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def polynomial_dependence_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weight_filtration_1 p (fun _ : ι => n) K ω γ).map (rename_polynomial_variables K n f).toLinearMap ≤
        weight_filtration_1 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weighted_polynomial_submodule_1 p (fun _ : ι => n) K ω γ).map (rename_polynomial_variables K n f).toLinearMap ≤
        weighted_polynomial_submodule_1 p (fun _ : ι' => n) K ω' (c * γ)

def ev_rename_polynomial_variables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : WittCoordinateLift p ι' S) (G : Pol_101 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (rename_polynomial_variables K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def polynomial_system_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    rename_polynomial_variables K n f (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (X l)) = disjoint_average_norm_dist_bounds p (fun _ : ι' => n) K (X (f l))

def polynomial_system_coefficient_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (witt_vector_ring p)),
    eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (rename f P) =
      WittVector.map (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f).toRingHom
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) P)

def mv_polynomial_system_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (rename_polynomial_variables K n f).toRingHom (r i)) →
    (associated_submodule_2 p K n k r).map (rename_polynomial_variables K n f).toLinearMap ≤ associated_submodule_2 p K n k' r'

def polynomial_ideal_product_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n)) (i : κ)
    (m : witt_vector_ring p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (C m * X a - X b * X c) →
    Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X a) ^ g} *
        weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ≤
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X b) ^ g} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' r) * weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k'

def polynomial_system_specialization_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → witt_vector_ring p)
      (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → witt_vector_ring p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    witt_polynomial_weight_condition p n s k' (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ)
        (fun j => γ j / 2) →
    witt_polynomial_weight_condition p n s k z ρ u g τ γ

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

def augmented_coordinate_level_weight_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ J / 4 →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, lie_hom_of_commutator (U j) ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
      lie_hom_of_commutator (V j) ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F)) →
    ∀ l, lie_hom_of_commutator (augmented_coordinates_1 z U V l) ≤ level_weight_1 τ l * (2 * J) ∧ level_weight_1 τ l ≤ 1 / 4

def polynomial_product_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, integral_polynomial_height_condition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * lie_hom_of_commutator (m j) ≤ 2 * J) →
    ∀ i, integral_polynomial_height_condition (polynomial_complexity_step k) Q' (2 * J) (extend_polynomial_family ρ u m i) ∧ eval (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m i) = 0

def polynomial_invariance_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      log_residue_norm (z (u j)) ≤ log_residue_norm (U j) ∧ log_residue_norm (m j) ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)) →
    (∀ j < s, g j ≤ polynomial_complexity_step k ∧
      (∀ φ : F →+* ℂ, house ((augmented_coordinates_1 z U V (sequence_windows u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((augmented_coordinates_1 z U V (sequence_windows u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (polynomial_complexity_step k : ℝ) ≤
          g j * (log_residue_norm (augmented_coordinates_1 z U V (sequence_windows u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ log_residue_norm (M * ∏ j, m j) ≤ (polynomial_complexity_step k : ℝ) * (2 * J)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 NumberField translated_modular_norm

namespace FractionalIdealHeight

lemma number_field_constant_pos (F : Type) [Field F] [NumberField F] : 0 < twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold twice_degree_sq_mul_exp_log_discriminant
  positivity

lemma ideal_norm_le_product_exp {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (log_residue_norm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, log_residue_norm, mul_div_cancel₀ _ hd.ne', derivation_finset_prod,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end FractionalIdealHeight

theorem exponential_bound_of_ideal_bound : ∀ (_ : homogeneous_specialization_condition), number_field_polynomial_condition_20 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (log_residue_norm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (FractionalIdealHeight.ideal_norm_le_product_exp u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (FractionalIdealHeight.number_field_constant_pos F) (Real.exp_pos _)))

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open NumberField

private lemma house_le_of_forall_norm_le {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma abs_norm_eq_prod_infinite_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma abs_integral_norm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ twice_degree_sq_mul_exp_log_discriminant F * c)
    (hx : integer_size_condition x c) :
    (twice_degree_sq_mul_exp_log_discriminant F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * twice_degree_sq_mul_exp_log_discriminant F * c) ^ Module.finrank ℚ F := by
  rw [abs_norm_eq_prod_infinite_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem logarithmic_height_theorem : arithmetic_polynomial_condition_9 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_loc_2879 : house (x : F) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := house_le_of_forall_norm_le _ hB hconj
  obtain ⟨hlo, hhi⟩ := abs_integral_norm_le x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have mul_map_div_of_fixed : w_arith.derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [w_arith.derivation_finset_prod, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_loc_2879, ?_, ?_⟩
  · refine h_loc_2879.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [w_arith.AllDegreesForm_1.log_residue_norm, mul_map_div_of_fixed, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [w_arith.AllDegreesForm_1.log_residue_norm, mul_map_div_of_fixed, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open NumberField Module
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

namespace ArithmeticValuations

theorem log_constant_eq_discriminant (F : Type) [Field F] [NumberField F] :
    Real.log (twice_degree_sq_mul_exp_log_discriminant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold twice_degree_sq_mul_exp_log_discriminant
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem number_field_constant_pos (F : Type) [Field F] [NumberField F] : 0 < twice_degree_sq_mul_exp_log_discriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold twice_degree_sq_mul_exp_log_discriminant
  positivity

end ArithmeticValuations

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_system_condition_holds_4 : mv_polynomial_system_condition := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ associated_submodule_2 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ associated_submodule_2 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem prime_field_polynomial_law : ev_rename_polynomial_variables := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end
