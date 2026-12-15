import P.ExistsBoundedAnnihilatorOfAeval_M57097

noncomputable section
namespace w_arith.LevelSeven_1
open Classical w_arith.PolyValuations

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def place_parameter_condition (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure QuadraticValuationEstimates : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def exists_integral_adjoint_separator (g : F) : F := D g / g
def sec_103 (g h : F) : F := symbol D δ g h / 2
def gram_form_eq_quadratic_of_sum (g h : F) : F :=
  sec_103 D δ g h ^ 2 + q g / g ^ 2 * exists_integral_adjoint_separator D h ^ 2 + q h / h ^ 2 * exists_integral_adjoint_separator D g ^ 2 + exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h
def size (g h : F) : Γ := max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)))
def transfer_derivation_bounds : F := gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 2 / u 3)
def valuation_test_element : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q U b + b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) / (1 + b) ^ 2
def recursive_weight_bound : F := exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 2 / u 3)

structure Com_101 : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  mat_109 : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) / n746359 w u ^ 2
def f670928 : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def o153732 : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def jacobian_matrix_identity : Γ := w ((∏ i, u i) * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4
def distinguished_field_element_5 : F := (u 0 + u 1) * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def SquareCornerBounds : Prop := o153732 D w u < f670928 D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def valuation_threshold_1 : Γ := if SquareCornerBounds D w u then w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7) * n746359 w u ^ 3
  else if w (u 0) = n746359 w u then jacobian_matrix_identity D w δ u else jacobian_matrix_identity D w δ (exi_116 u)
def strict_valuation_product_bounds : Γ := max (max ((f670928 D w u * o153732 D w u) ^ 7)
    (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7))
  (max ((scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8) (valuation_threshold_1 D w δ u ^ 14))
def exists_transformed_value_lt_threshold : Prop := ∃ i, o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u
def arithmetic_compatibility_of_three_comparisons : Γ := if h : exists_transformed_value_lt_threshold D w u then strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq h.choose u)
  else max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def valuation_constraint (E : F) : Prop := (SquareCornerBounds D w u ∧ E = valuation_test_element D δ q u / u 0) ∨ ((∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i u)) ∧
  ((w (u 0) = n746359 w u ∧ E = transfer_derivation_bounds D δ q u / u 0) ∨ (w (u 0) < n746359 w u ∧ w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u ∧
    E = u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2)))
def exists_fixed_tripotent_of_idempotent (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def wit_100 : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, valuation_constraint D w δ q (u ∘ σ) E → exists_fixed_tripotent_of_idempotent w (u ∘ σ) E < arithmetic_compatibility_of_three_comparisons D w δ u
def pair_sum_valuation_lt_threshold : Prop := ∀ i j, w (u i + u j) < n746359 w u

def exists_valuation_adapted_coordinates : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def exists_finite_bihomogeneous_relations : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => exists_integral_adjoint_separator D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => sec_103 D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u)
def valuation_monomial_lt_comparison : Set F := bounded_multi_indices 400 (exists_finite_bihomogeneous_relations D δ u)

def integral_field_realization_norm_of_coords (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ valuation_constraint D w δ q (u ∘ c.1) c.2
  then exists_fixed_tripotent_of_idempotent w (u ∘ h.choose.1) h.choose.2 else 0
def valuation_parameters : List F := [valuation_test_element D δ q u, transfer_derivation_bounds D δ q u,
  u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2,
  u 0 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7 - u 1 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7]
def valuation_locus : Set F := bounded_multi_indices 400 (exists_finite_bihomogeneous_relations D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ))
def valuation_pow_degree_le_of_total_degree_le (i : Fin 4) : ℤ := sum_109 (w (u i)) - sum_109 (n746359 w u)

end w_arith.LevelSeven_1
