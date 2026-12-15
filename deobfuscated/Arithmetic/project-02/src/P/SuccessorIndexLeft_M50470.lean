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

theorem lift_exponent_transform_comp {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : lift_exponent_transform (r := r) (ψ ∘ φ) = lift_exponent_transform ψ ∘ lift_exponent_transform φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [lift_exponent_transform, h]

theorem lift_exponent_transform_id {σ : Type} {r : ℕ} : lift_exponent_transform (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [lift_exponent_transform, h]

section
variable (K : BlockMatrixModel A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def truncated_power_transform (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ) : FiniteRelationWitnesses K dep → ℤ
  | .inl x => if top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) ≤ c x.1 + x.2 then transform_relation_coeffs K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem truncated_power_transform_zero (u : ℤ) : truncated_power_transform K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [truncated_power_transform, transform_relation_coeffs, not_lt.2]
  | inr x => rfl

theorem transform_relation_coeffs_eq (u : ℤ) : truncated_power_transform K dep τ u (fun β => top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = transform_relation_coeffs K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (exists_bihomogeneous_coordinates : ScaledRoundingBounds K dep τ)
include exists_bihomogeneous_coordinates

theorem scaled_filtration_binomial_sum (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ) (β : FilteredNilpotentGenerators dep) {i : ℕ}
    (hT : i ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) : truncated_power_transform K dep τ u c v (scaled_filtration_equivariant_le K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (scaled_filtration_equivariant_le K dep τ β k) else v (scaled_filtration_equivariant_le K dep τ β i) := by
  cases i with
  | zero => simp [truncated_power_transform, scaled_filtration_equivariant_le]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, scaled_filtration_equivariant_le K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := exists_bihomogeneous_coordinates.inl_of_index_le_top _ _ x hT hx
    simp only [hx, truncated_power_transform, transform_relation_coeffs, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem scaled_filtration_exponent_comp [DecidableEq ι] (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (β : FilteredNilpotentGenerators dep)
    (hc : c β + 1 ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) : truncated_power_transform K dep τ u (c + Pi.single β 1) =
      transfer_exponent (scaled_filtration_equivariant_le K dep τ β (c β + 1)) (scaled_filtration_equivariant_le K dep τ β (c β)) u ∘ truncated_power_transform K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, transfer_exponent]
  by_cases hx : x = scaled_filtration_equivariant_le K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, scaled_filtration_binomial_sum exists_bihomogeneous_coordinates u c v β hc, scaled_filtration_binomial_sum exists_bihomogeneous_coordinates u _ v β hc,
      scaled_filtration_binomial_sum exists_bihomogeneous_coordinates u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have eva_108 : top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← exists_bihomogeneous_coordinates.decode_succ_eq_inl x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem local_model_of_finite_prime_condition [Fintype ι] [DecidableEq ι] (h_arg_10292 : finite_prime_projector_condition) {K : BlockMatrixModel A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (exists_bihomogeneous_coordinates : ScaledRoundingBounds K dep τ) {q : Nat.Primes}
    (Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (int_109 : ∀ α, Loc (Z α))
    (exists_square_parameter_configuration : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) →
      orbit_approximation Z pt (lift_exponent_transform (transfer_exponent (scaled_filtration_equivariant_le K dep τ β (i + 1)) (scaled_filtration_equivariant_le K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : FilteredNilpotentGenerators dep → ℕ), (∀ β, c β ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) → ∑ β, c β = N →
      orbit_approximation Z pt (lift_exponent_transform (truncated_power_transform K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨local_valuation_transfer_of_variable_family, -, hcomp, -⟩ := h_arg_10292 Z pt int_109
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [truncated_power_transform_zero, lift_exponent_transform_id] using local_valuation_transfer_of_variable_family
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
    have h_le_71 : ∀ β', c₀ β' ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_loc_18630 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) := h_loc_18630 ▸ hle β
    have h_cont_63 := hcomp _ _ _ _ _ _ (ih c₀ h_le_71 h_loc_11045) (exists_square_parameter_configuration β (c₀ β) htop)
    rw [← lift_exponent_transform_comp, ← scaled_filtration_exponent_comp exists_bihomogeneous_coordinates u c₀ β htop, ← hsplit] at h_cont_63
    convert h_cont_63 using 1 <;> push_cast <;> ring

end finite_prime_bound

open finite_prime_bound in
theorem core_descent_holds : core_descent_1 := by
  intro h_arg_3960 h_arg_10292 A n ι _ _ K dep τ h_loc_17708 h_loc_8965 q Z pt u p δ int_109 hp hδ exists_square_parameter_configuration
  have exists_bihomogeneous_coordinates := h_arg_3960 K dep τ h_loc_17708 h_loc_8965
  obtain ⟨-, hmono, -, -⟩ := h_arg_10292 Z pt int_109
  have hN : ∑ β : FilteredNilpotentGenerators dep, top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ K.Q ^ 15 :=
    calc ∑ β : FilteredNilpotentGenerators dep, top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ ∑ _β : FilteredNilpotentGenerators dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (exists_bihomogeneous_coordinates.top_mem _).2.2.1
      _ = Fintype.card (prime_place_data K dep) := by simp [prime_place_data, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := exists_bihomogeneous_coordinates.card.2.1
  have hN' : ((∑ β : FilteredNilpotentGenerators dep, top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_63 := local_model_of_finite_prime_condition h_arg_10292 exists_bihomogeneous_coordinates Z pt u int_109 (fun β i hi => exists_square_parameter_configuration β i hi) _
    (fun β => top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (fun _ => le_rfl) rfl
  rw [transform_relation_coeffs_eq] at h_cont_63
  exact hmono _ _ _ _ _ h_cont_63 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
