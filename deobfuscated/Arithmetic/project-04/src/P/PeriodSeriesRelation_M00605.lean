import Mathlib
import P.DistLeOfRareResidueError_M84076

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2 residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

noncomputable section

theorem period_series_relation {l : ℂ} (Λ : PeriodPairCorrespondence l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → GeneratedDegreeBound →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (h_loc_11649 : ∀ x, ∀ i ∈ J, Φ x (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (coordinate_absolute_weight : Fin m → ℕ)
    (h_lt_1292 : ∀ ν, Finsupp.weight coordinate_absolute_weight (μ ν) < w)
    (hlo_168 : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ characteristic_locus J N, ∀ x, t x - Φ x q ∈ weighted_order_ideal coordinate_absolute_weight w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : GeneratedDegreeBound →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, h_loc_11649 p.1 i hi, mul_zero, map_zero]
  have h_mem_495 : ∀ q ∈ characteristic_locus J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (characteristic_locus J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J N n)) := by
      rw [characteristic_locus, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (dist_le_of_rare_residue_error J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := hlo_168 fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have wed_100 : Ψ q = v := by
      funext p
      obtain ⟨x, h_loc_2383⟩ := p
      have h1 := hqt x (μ h_loc_2383) (h_lt_1292 h_loc_2383)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ h_loc_2383) (Φ x q) = v (x, h_loc_2383)
      rw [← h1, map_sum, Finset.sum_eq_single h_loc_2383]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← wed_100]
    exact h_mem_495 q hq
  have := finrank_span_polynomial_images_le J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {m : ℕ}

def lie_word_functional_of_index_bounds (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (coordinate_absolute_weight : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ characteristic_locus J N, ∀ γ ∈ Γ, t γ - projective_residue_value Λ u (p1 + γ) q ∈ weighted_order_ideal coordinate_absolute_weight W

section Num_100

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (coordinate_absolute_weight : Fin m → ℕ) (W : ℕ)

theorem lie_word_bound_add (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W t1) (h2 : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W t2) :
    lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W (t1 + t2) := by
  obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms, e1⟩ := h1
  obtain ⟨definable_formula_exists_arrays, rat_norm_inv_two_le_one, e2⟩ := h2
  refine ⟨bracket_quadratic_form_le + definable_formula_exists_arrays, Submodule.add_mem _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem prime_power_window_zero : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem lie_word_bound_sum {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W (t a)) : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prime_power_window_zero Λ u p1 Γ J N coordinate_absolute_weight W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact lie_word_bound_add Λ u p1 Γ J N coordinate_absolute_weight W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem lie_word_functional_congr (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : lie_word_functional_of_index_bounds Λ u p1 Γ J N coordinate_absolute_weight W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end Num_100

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

