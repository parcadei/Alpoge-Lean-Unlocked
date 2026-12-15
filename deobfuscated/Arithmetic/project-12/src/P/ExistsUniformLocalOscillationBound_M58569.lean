import P.ExistsBoundedAnnihilatorOfAeval_M57097
import P.Place_M20165

noncomputable section
namespace w_arith.ExtValProp
open Classical w_arith.PolyValuations

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure Com_101 (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  mat_109 : ∀ i j, i ≠ j → exi_101 D a i j ≠ 0

def pro_100 (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def max_101 (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then exi_116 a else a
def tra_100 (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], exi_116 a, ![a 3, a 2, a 1, a 0]] k
def loc_100 (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := exi_101 D a 3 1 / (a 1 * a 3)
def generic_fiber_trdeg_formula (a : Fin 4 → F) : F := lam D a ^ 2 * loc_100 a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def m768693 (k : Fin 4) : F := 4 * row_100 D a (δ ∘ a) k
def valuation_center_1 : F := loc_100 a * lam D a * symbol D δ (loc_100 a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def gro_100 : F := (m768693 D δ a 0 ^ 2 + a 1 * a 2 * exi_101 D a 1 3 * exi_101 D a 2 3) / a 0 ^ 7
def dis_108 : F := (a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
  exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1 + loc_100 a * a 0 * exi_101 D a 1 3)) / a 2 ^ 14

def e721402 : Γ := max (w (a 0)) (w (a 1)) / n746359 w a
def o097893 : Γ := w (loc_100 a) / n746359 w a ^ 8
def exists_factorial_unit_bound : Γ := w (exi_101 D a 0 1) / n746359 w a ^ 2
def exi_136 (k : Fin 4) : Γ := w (m768693 D δ a k) / n746359 w a ^ 3
def wei_130 : Γ := Finset.univ.sup (exi_136 D w δ a)
def measure_regular_on : Prop := if e721402 w a < 1 then exists_factorial_unit_bound D w a < e721402 w a * f670928 D w a ∧ exi_136 D w δ a 2 < e721402 w a * f670928 D w a
  else e721402 w (exi_116 a) = 1 ∧ o097893 w a < 1 ∧ o153732 D w a < f670928 D w a ∧ wei_130 D w δ a < f670928 D w a
def p531163 : Γ := f670928 D w a ^ 4 * o097893 w a ^ 2 / (e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8))
def distinguished_value_1 : Γ := max (max ((o153732 D w a * f670928 D w a) ^ 2) (p531163 D w a))
  (if o097893 w a < e721402 w a ^ 8 then w (valuation_center_1 D δ a) ^ 2 else 0)
def val_173 : Γ := n746359 w a * if w (a 0) = n746359 w a then w (gro_100 D δ a)
  else if w (a 2) = n746359 w a then w (dis_108 D δ a) else w (dis_108 D δ ![a 0, a 2, a 1, a 3])
def dis_105 : Γ := Finset.univ.sup fun k => val_173 D w δ (tra_100 k a)
def valuation_threshold : Γ := if distinguished_value_1 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2 then o153732 D w a * f670928 D w a
  else dis_105 D w δ a
def derivation_embedding_entry : Γ := f670928 D w a / scaled_from_cols_weight_le w a
def SquareCornerBounds : Prop := o097893 w a < w 4 * scaled_from_cols_weight_le w a ^ 8
def value_group_condition (X : Γ) : Prop := ∃ s, measure_regular_on D w δ (max_101 s a) ∧ distinguished_value_1 D w δ (max_101 s a) = X ^ 2 ∧
  valuation_threshold D w δ (max_101 s a) ≤ w 2 * X
def Full_1 (X : Γ) : Prop := value_group_condition D w δ a X ∧ (o097893 w a = scaled_from_cols_weight_le w a ^ 8 ∨ w (valuation_center_1 D δ a) = X)

variable (ζ : F)
def exi_103 (q : Fin 3 × Bool) : Fin 4 → F := max_101 q.2 (pro_100 ζ q.1 a)
def valuation_parameter_1 : Γ := if h : ∃ q, measure_regular_on D w δ (exi_103 a ζ q) then distinguished_value_1 D w δ (exi_103 a ζ h.choose)
  else if h : ∃ q, e721402 w (exi_103 a ζ q) < 1 then
    max (exists_factorial_unit_bound D w (exi_103 a ζ h.choose) * f670928 D w a) (exi_136 D w δ (exi_103 a ζ h.choose) 2 ^ 2) ^ 2
  else max (f670928 D w a) (wei_130 D w δ a) ^ 4
def zpow_mul_mem_padic_int_iff : Γ := if h : ∃ q, measure_regular_on D w δ (exi_103 a ζ q) then valuation_threshold D w δ (exi_103 a ζ h.choose)
  else if h : ∃ q, e721402 w (exi_103 a ζ q) < 1 then dis_105 D w δ (exi_103 a ζ h.choose) else dis_105 D w δ a
def LatticeSpanningWitness (X : Γ) : Prop := (¬ ∃ q, measure_regular_on D w δ (exi_103 a ζ q)) ∧ valuation_parameter_1 D w δ a ζ = X ^ 2 ∧ zpow_mul_mem_padic_int_iff D w δ a ζ ≤ w 2 * X

def exists_valuation_adapted_coordinates : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = exi_101 D a i j}
def exists_finite_bihomogeneous_relations : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (exi_101 D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := tra_100 k (pro_100 ζ i a)
    [loc_100 b, valuation_center_1 D δ b, gro_100 D δ b, dis_108 D δ b, dis_108 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (m768693 D δ b)
def valuation_monomial_lt_comparison : Set F := bounded_multi_indices 200 (exists_finite_bihomogeneous_relations D δ a ζ)

end w_arith.ExtValProp
