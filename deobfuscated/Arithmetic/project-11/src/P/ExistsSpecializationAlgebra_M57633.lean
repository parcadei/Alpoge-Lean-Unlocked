module

public import P.NormalizedCoeffAutomorphism_M93018

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Place_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma valuation_bound_of_some {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : admissible_partial_map Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : uniform_points_of_dehomogenization_2 Ψ o = some p) : valuation_bound_of_not_integral Ψ c p = c o := funext fun _ => partial_map_value_of_some h.uniform_points_of_dehomogenization_2 e
lemma exists_point_of_indicator_one {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : valuation_bound_of_not_integral Ψ c p t = 1) : ∃ o, uniform_points_of_dehomogenization_2 Ψ o = some p := exists_preimage_of_value_one e

lemma ordered_tuple_condition.exists_specialization_algebra {R : Type} {e : J ≃ Fin n} {k : J → R} (h : ordered_tuple_condition e k) (r : R) (m j : ℕ) :
    m * common_zero_iff_of_span_eq (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ common_zero_iff_of_span_eq (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.exists_specialization_algebra (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, card_filter_eq_count, card_filter_eq_count,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → modular_matrix_space T) : J ⊕ J' → modular_matrix_space T := Sum.elim (fun s => ι (e s % m)) 0

lemma translated_frame_family_estimate (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → modular_matrix_space T) (c : modular_matrix_space T × J → Option (Fin b) → F)
    (k : modular_matrix_space T → J → Option (Fin b) → F) (φ : modular_matrix_space T → J → Option (J ⊕ J'))
    (hφ : ∀ g, TranslatedFrame (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, ordered_tuple_condition e (k g)) (γ : Fin b → F) (g : modular_matrix_space T) :
    m * common_zero_iff_of_span_eq (fun s => valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) = arithmeticAction_1 γ) ≤
      ∑ j ∈ range m, common_zero_iff_of_span_eq (k (g - ι j) · = arithmeticAction_1 γ) + m * m := by
  have h1 : common_zero_iff_of_span_eq (fun s => valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) = arithmeticAction_1 γ) ≤
      ∑ j ∈ range m, common_zero_iff_of_span_eq fun s => k (g - ι j) s = arithmeticAction_1 γ ∧ (e s : ℕ) % m = j := by
    simp only [← card_filter_eq_count]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := exists_point_of_indicator_one (eq_arithmetic_action_iff.1 hs).1
    rw [valuation_bound_of_some (admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := weierstrass_values_comparison.1 (left_lookup_eq_some_iff.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).exists_specialization_algebra (arithmeticAction_1 γ) m j).trans (by simp [sum_add_distrib])

lemma injective_sum_count_estimate {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma dyadic_sum_injective {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → modular_matrix_space T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (valuation_nat_cast_eq_one_of_ne_zero T₁ i) 0, fun j => Fin.append 0 (valuation_nat_cast_eq_one_of_ne_zero T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← decode_encode_of_lt_two_pow hi, ← decode_encode_of_lt_two_pow hi']
    exact congrArg integral_field_realization_norm_of_coords (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← decode_encode_of_lt_two_pow hj, ← decode_encode_of_lt_two_pow hj']
    exact congrArg integral_field_realization_norm_of_coords (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end Ari_102.PolynomialEliminationData.Place_1
