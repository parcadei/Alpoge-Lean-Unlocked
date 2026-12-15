import P.EvalNestedClearDenominators_M50079

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1.PolynomialDegree_2
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev polynomial_coordinate_space : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev rational_polynomial_data : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (rational_polynomial_data a ξ) := Fintype.ofFinite _

abbrev Variants_1 : Type := polynomial_coordinate_space 𝓛 ⊕ (Unit ⊕ rational_polynomial_data a ξ)

abbrev finrank_add_one_of_cyclic_ker : ℕ := Fintype.card (Variants_1 𝓛 a ξ)

def exists_weighted_enumeration : Fin (finrank_add_one_of_cyclic_ker 𝓛 a ξ) ≃ Variants_1 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev uniform_derivation_property : Type := Fin 𝓛.s ⊕ Fin (finrank_add_one_of_cyclic_ker 𝓛 a ξ)

variable {𝓛} in
def index_of_mem_image {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem embedding_index_of_mem_image {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (index_of_mem_image h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem measurable_event_mem_matrix_space (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem add_shift_ne_zero (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem nat_abs_shift_le_one (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def variant_polynomial (δ : Variants_1 𝓛 a ξ) : MvPolynomial (uniform_derivation_property 𝓛 a ξ) ℤ := X (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm δ))

def exists_geometric_bound_of_generators (l : Fin d) : MvPolynomial (uniform_derivation_property 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (index_of_mem_image h)) else variant_polynomial 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem index_of_image_eq (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : index_of_mem_image h = j :=
  𝓛.e.injective (embedding_index_of_mem_image h)

theorem generator_image_eq_variable (j : Fin 𝓛.s) : exists_geometric_bound_of_generators 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [exists_geometric_bound_of_generators, measurable_event_mem_matrix_space, ↓reduceDIte, index_of_image_eq]

theorem generator_eq_variant_sub_shift (u : polynomial_coordinate_space 𝓛) : exists_geometric_bound_of_generators 𝓛 a ξ u.1 = variant_polynomial 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [exists_geometric_bound_of_generators, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ uniform_derivation_property 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) P

def presentation_relation : Variants_1 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ uniform_derivation_property 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (variant_polynomial 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (variant_polynomial 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

def binary_witt_polynomials : PointedFieldExtension (Fin 𝓛.s) (finrank_add_one_of_cyclic_ker 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => presentation_relation 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ j)

def shifted_polynomial_coordinates : Variants_1 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def exi_109 : uniform_derivation_property 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => shifted_polynomial_coordinates 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ j)

def directional_derivative_coordinates (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : Variants_1 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def tangent_1 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (uniform_derivation_property 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => directional_derivative_coordinates 𝓛 a ξ v i (exists_weighted_enumeration 𝓛 a ξ j)

theorem eval_variant_polynomial (δ : Variants_1 𝓛 a ξ) : aeval (exi_109 𝓛 a ξ) (variant_polynomial 𝓛 a ξ δ) = shifted_polynomial_coordinates 𝓛 a ξ δ := by
  simp [variant_polynomial, exi_109]

theorem aeval_eq_quotient_map (l : Fin d) : aeval (exi_109 𝓛 a ξ) (exists_geometric_bound_of_generators 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [exists_geometric_bound_of_generators, h, ↓reduceDIte]
    simp [exi_109, embedding_index_of_mem_image h]
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨l, h⟩, map_sub, eval_variant_polynomial]
    simp [shifted_polynomial_coordinates]

theorem aeval_generator_substitution (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (exi_109 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_eq_quotient_map 𝓛 a ξ l

theorem eval_nested_rename_inl (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (lift 𝓛 a ξ P) = eval_nested_mv_polynomial c a P := by
  rw [eval_nested_clear_denominators, eval_nested_clear_denominators, lift, aeval_aeval_int, aeval_generator_substitution]

variable {𝓛 a}

theorem presentation_relation_vanishes (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) (δ : Variants_1 𝓛 a ξ) :
    eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (presentation_relation 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [presentation_relation, eval_nested_rename_inl, ← aeval_substitution]
    exact hS.1 u.1 u.2
  · simp [presentation_relation, eval_nested_clear_denominators, aeval_rename, eval_variant_polynomial, shifted_polynomial_coordinates]
  · rw [presentation_relation, map_sub, eval_nested_rename_inl, eval_nested_clear_denominators, eval_nested_clear_denominators, aeval_rename, aeval_rename]
    simp [Function.comp_def, eval_variant_polynomial, shifted_polynomial_coordinates]

theorem normalized_point_ne_zero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : uniform_derivation_property 𝓛 a ξ) : exi_109 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [exi_109, Sum.elim_inr]
    rcases exists_weighted_enumeration 𝓛 a ξ j with u | _ | z
    · exact add_shift_ne_zero a u.1
    · exact one_ne_zero
    · exact z.2

end w_arith.RelativeForm_1.PolynomialFamilies
