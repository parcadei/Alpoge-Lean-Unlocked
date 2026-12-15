import P.EtaleSolutionProductRatio_M67850

noncomputable section
namespace w_arith.PolyValuations
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure Com_101 (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  mat_109 : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def exi_101 (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def row_100 (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def specialize_height_data (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def quadruple_differential (δ : F → F) (a : Fin 4 → F) : F :=
  specialize_height_data a * symbol D δ (specialize_height_data a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def specialize_binary_polynomial (a : Fin 4 → F) : F := exi_101 D a 2 3 ^ 5 * (exi_101 D a 1 2 ^ 7 + exi_101 D a 1 3 ^ 7) / a 1 ^ 24
def mul_eq_map_inv_of_inv_eq (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def exi_116 (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def n746359 : Γ := Finset.univ.sup fun i => w (a i)
def f670928 : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) / n746359 w a ^ 2
def o153732 : Γ := max (w (exi_101 D a 0 1)) (w (exi_101 D a 2 3)) / n746359 w a ^ 2
def scaled_from_cols_weight_le : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / n746359 w a
def bound_succ_of_transfer : Γ := (Finset.univ.sup fun k => w (row_100 D a (δ ∘ a) k)) / n746359 w a ^ 3
def valuation_threshold_1 : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (quadruple_differential D δ a) * n746359 w a ^ 3
  else w (row_100 D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < n746359 w a then 2 else 0)) / n746359 w a ^ 3
def strict_valuation_product_bounds : Γ := max (max ((f670928 D w a * o153732 D w a) ^ 12)
    ((w (specialize_height_data a) / n746359 w a ^ 7 * f670928 D w a ^ 2) ^ 12 / scaled_from_cols_weight_le w a ^ 59))
  (max (scaled_from_cols_weight_le w a ^ 11 * f670928 D w a ^ 10 * valuation_threshold_1 D w δ a ^ 14) (scaled_from_cols_weight_le w a * valuation_threshold_1 D w δ a ^ 24))
def arithmetic_compatibility_of_three_comparisons : Γ :=
  if h : ∃ i, o153732 D w (mul_eq_map_inv_of_inv_eq i a) < f670928 D w a then strict_valuation_product_bounds D w δ (mul_eq_map_inv_of_inv_eq h.choose a)
  else max (f670928 D w a) (bound_succ_of_transfer D w δ a) ^ 24
def exists_finite_level_representatives : Γ := ((∏ i, o153732 D w (mul_eq_map_inv_of_inv_eq i a)) / f670928 D w a) ^ 12

def exists_valuation_adapted_coordinates : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = exi_101 D a i j}
def exists_finite_bihomogeneous_relations : List F := List.ofFn a ++ List.ofFn (row_100 D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (exi_101 D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [specialize_height_data (mul_eq_map_inv_of_inv_eq i a), quadruple_differential D δ (mul_eq_map_inv_of_inv_eq i a), specialize_binary_polynomial D (mul_eq_map_inv_of_inv_eq i a), specialize_binary_polynomial D (exi_116 (mul_eq_map_inv_of_inv_eq i a))]
def valuation_monomial_lt_comparison : Set F := bounded_multi_indices 400 (exists_finite_bihomogeneous_relations D δ a)

def ternary_coefficient_matrix {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := ternary_coefficient_matrix (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  row_100 D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def exists_invertible_matrix_of_embeddings {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def number_field_integrality_condition : Prop := ∀ k, w (a k) = n746359 w a → ∀ i j,
  w ((exists_invertible_matrix_of_embeddings (sig D δ a k)).adjugate i j) < (f670928 D w a * n746359 w a) ^ 2

end w_arith.PolyValuations
