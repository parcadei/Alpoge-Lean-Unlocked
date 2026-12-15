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
    {p : G × J} (e : uniform_points_of_dehomogenization_2 Ψ o = some p) : valuation_bound_of_not_integral Ψ c p = c o := by
  funext t
  exact partial_map_value_of_some h.uniform_points_of_dehomogenization_2 e
lemma exists_point_of_indicator_one {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : valuation_bound_of_not_integral Ψ c p t = 1) : ∃ o, uniform_points_of_dehomogenization_2 Ψ o = some p := by
  exact exists_preimage_of_value_one e

lemma ordered_tuple_condition.exists_specialization_algebra {R : Type} {e : J ≃ Fin n} {k : J → R} (h : ordered_tuple_condition e k) (r : R) (m j : ℕ) :
    m * common_zero_iff_of_span_eq (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ common_zero_iff_of_span_eq (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.exists_specialization_algebra (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold common_zero_iff_of_span_eq
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨uniform_bound_self_adjoint_integral_matrix, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h uniform_bound_self_adjoint_integral_matrix (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → modular_matrix_space T) : J ⊕ J' → modular_matrix_space T := Sum.elim (fun s => ι (e s % m)) 0

lemma translated_frame_family_estimate (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → modular_matrix_space T) (c : modular_matrix_space T × J → Option (Fin b) → F)
    (k : modular_matrix_space T → J → Option (Fin b) → F) (φ : modular_matrix_space T → J → Option (J ⊕ J'))
    (hφ : ∀ g, TranslatedFrame (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, ordered_tuple_condition e (k g)) (γ : Fin b → F) (g : modular_matrix_space T) :
    m * common_zero_iff_of_span_eq (fun s => valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) = arithmeticAction_1 γ) ≤
      ∑ j ∈ range m, common_zero_iff_of_span_eq (k (g - ι j) · = arithmeticAction_1 γ) + m * m := by
  have hΨ : admissible_partial_map (matrix_specialization_of_nonzero_coord (shift e m ι) φ) := admissible_partial_map.matrix_specialization_of_nonzero_coord fun g => (hφ g).inj
  have sub : (univ.filter fun s => valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) = arithmeticAction_1 γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = arithmeticAction_1 γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := exists_point_of_indicator_one h1
    have hc := valuation_bound_of_some hΨ c ho
    rw [left_lookup_eq_some_iff, weierstrass_values_comparison] at ho
    obtain ⟨hm1, par_101⟩ := ho
    have h_le_1058 : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq par_101
    have hlo_102 := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← h_le_1058, ← hlo_102, ← hs, hc]
  calc m * common_zero_iff_of_span_eq (fun s => valuation_bound_of_not_integral (matrix_specialization_of_nonzero_coord (shift e m ι) φ) c (g, s) = arithmeticAction_1 γ)
      ≤ m * ∑ j ∈ range m, common_zero_iff_of_span_eq (fun s => k (g - ι j) s = arithmeticAction_1 γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold common_zero_iff_of_span_eq; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * common_zero_iff_of_span_eq (fun s => k (g - ι j) s = arithmeticAction_1 γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (common_zero_iff_of_span_eq (k (g - ι j) · = arithmeticAction_1 γ) + m) := sum_le_sum fun j _ => (hk _).exists_specialization_algebra _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma injective_sum_count_estimate {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma dyadic_sum_injective {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → modular_matrix_space T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (valuation_nat_cast_eq_one_of_ne_zero T₁ i) 0, fun j => Fin.append 0 (valuation_nat_cast_eq_one_of_ne_zero T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : valuation_nat_cast_eq_one_of_ne_zero T₁ i = valuation_nat_cast_eq_one_of_ne_zero T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : valuation_nat_cast_eq_one_of_ne_zero T₂ j = valuation_nat_cast_eq_one_of_ne_zero T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← decode_encode_of_lt_two_pow hi, e1, decode_encode_of_lt_two_pow hi'], by rw [← decode_encode_of_lt_two_pow hj, e2, decode_encode_of_lt_two_pow hj']⟩

end
end Ari_102.PolynomialEliminationData.Place_1
