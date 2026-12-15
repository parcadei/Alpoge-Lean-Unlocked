import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace finite_prime_bound

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type}

theorem theta_condition_comp {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    theta_addition_condition_of_plane_curve (C := C) (ψ ∘ φ) = theta_addition_condition_of_plane_curve ψ ∘ theta_addition_condition_of_plane_curve φ := rfl

theorem theta_condition_id {σ C : Type} : theta_addition_condition_of_plane_curve (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : BlockMatrixModel A n) (dep : ι → ℕ)

def truncated_power_transform (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ) : FiniteRelationWitnesses K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (scaled_filtration_equivariant_le K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem truncated_power_transform_zero (u : ℤ) : truncated_power_transform K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [truncated_power_transform]
  | inr x => rfl

theorem truncated_power_transform_eq_coeffs (τ : ι → ℝ≥0) (u : ℤ) :
    truncated_power_transform K dep u (fun β => commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = transform_relation_coeffs K dep τ u := by
  funext v x
  cases x <;> rfl

theorem successor_index_left (β : FilteredNilpotentGenerators dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    scaled_filtration_equivariant_le K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem scaled_filtration_binomial_sum (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ)
    (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    truncated_power_transform K dep u c v (scaled_filtration_equivariant_le K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (scaled_filtration_equivariant_le K dep β k) := by
  cases i with
  | zero => simp [truncated_power_transform, scaled_filtration_equivariant_le]
  | succ j =>
    rw [successor_index_left β (by omega)]
    simp only [truncated_power_transform]
    simp only [hi, ↓reduceIte]

theorem scaled_filtration_exponent_comp [DecidableEq ι] (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (β : FilteredNilpotentGenerators dep)
    (hc : c β < K.Q ^ 13 + 1) :
    truncated_power_transform K dep u (c + Pi.single β 1) =
      transfer_exponent (scaled_filtration_equivariant_le K dep β (c β + 1)) (scaled_filtration_equivariant_le K dep β (c β)) u ∘ truncated_power_transform K dep u c := by
  funext v x
  have hr := successor_index_left (K := K) β hc
  simp only [Function.comp_apply, transfer_exponent]
  by_cases hx : x = scaled_filtration_equivariant_le K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, scaled_filtration_binomial_sum u c v β le_rfl hc.le, hr]
    simp only [truncated_power_transform, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_exists_120 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FilteredNilpotentGenerators dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have eva_108 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [truncated_power_transform]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_exists_120.mpr h1, ↓reduceIte]
      · have h2 := mt h_exists_120.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem local_model_of_finite_prime_condition [Fintype ι] [DecidableEq ι] (h_arg_10292 : finite_prime_projector_condition) {K : BlockMatrixModel A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (exists_bihomogeneous_coordinates : ScaledRoundingBounds K dep τ) {q : Nat.Primes}
    (Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (int_109 : ∀ α, Loc (Z α))
    (exists_square_parameter_configuration : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) →
      orbit_approximation Z pt (theta_addition_condition_of_plane_curve (transfer_exponent (scaled_filtration_equivariant_le K dep β (i + 1)) (scaled_filtration_equivariant_le K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : FilteredNilpotentGenerators dep → ℕ), (∀ β, c β ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) → ∑ β, c β = N →
      orbit_approximation Z pt (theta_addition_condition_of_plane_curve (truncated_power_transform K dep u c)) (N * p) (N * δ) := by
  obtain ⟨local_valuation_transfer_of_variable_family, -, hcomp, -⟩ := h_arg_10292 Z pt int_109
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [truncated_power_transform_zero, theta_condition_id] using local_valuation_transfer_of_variable_family
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      simp [szp_100] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_loc_11045 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_le_71 : ∀ β', c₀ β' ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_loc_18630 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) := h_loc_18630 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (exists_bihomogeneous_coordinates.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
      omega
    have h_cont_63 := hcomp _ _ _ _ _ _ (ih c₀ h_le_71 h_loc_11045) (exists_square_parameter_configuration β (c₀ β) htop)
    rw [← theta_condition_comp, ← scaled_filtration_exponent_comp u c₀ β hQ, ← hsplit] at h_cont_63
    convert h_cont_63 using 1 <;> push_cast <;> ring

end finite_prime_bound

open finite_prime_bound in
theorem core_descent_holds : core_descent_1 := by
  intro h_arg_3960 h_arg_10292 A n ι _ _ K dep τ h_loc_17708 h_loc_8965 q Z pt u p δ int_109 hp hδ exists_square_parameter_configuration
  have exists_bihomogeneous_coordinates := h_arg_3960 K dep τ h_loc_17708 h_loc_8965
  obtain ⟨-, hmono, -, -⟩ := h_arg_10292 Z pt int_109
  have hN : ∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ K.Q ^ 15 :=
    calc ∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ ∑ _β : FilteredNilpotentGenerators dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (exists_bihomogeneous_coordinates.generators_mem_ker_of_span_eq _).2.1
      _ = Fintype.card (prime_place_data K dep) := by simp [prime_place_data, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := exists_bihomogeneous_coordinates.card.2.1
  have hN' : ((∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_63 := local_model_of_finite_prime_condition h_arg_10292 exists_bihomogeneous_coordinates Z pt u int_109 (fun β i hi => exists_square_parameter_configuration β i hi) _
    (fun β => commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (fun _ => le_rfl) rfl
  rw [truncated_power_transform_eq_coeffs] at h_cont_63
  exact hmono _ _ _ _ _ h_cont_63 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
