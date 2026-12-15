import P.SubOneSmallOfEighthPowSmall_M40889

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := exi_101 D a i j / (a i * a j)

def derivation_quadruple_valuation_condition (D : Derivation K F F) (a : Fin 4 → F) (com_109 : K) (exists_rational_intertwiner_of_weight_vanishing : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = n746359 w a → w (a j) = n746359 w a →
    w (la D a i j / algebraMap K F com_109 - algebraMap K F (exists_rational_intertwiner_of_weight_vanishing j - exists_rational_intertwiner_of_weight_vanishing i)) < 1
end

def h_arg_14255.local_matrix_subgroup : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → ExtValProp.Com_101 D b → ExtValProp.e721402 w b < 1 →
  (ExtValProp.e721402 w b * f670928 D w b) ^ 2 ≤ X → ExtValProp.exists_factorial_unit_bound D w b * f670928 D w b ≤ X → ExtValProp.dis_105 D w δ b < X →
  ExtValProp.exi_136 D w δ b 2 ^ 2 < X ∧ ExtValProp.exists_factorial_unit_bound D w b * f670928 D w b < X

def h_arg_14255.scaled_corrections_mem_valuation_subring : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → ExtValProp.Com_101 D a →
  ExtValProp.LatticeSpanningWitness D w δ a ζ X → (∀ q, ¬ ExtValProp.e721402 w (ExtValProp.exi_103 a ζ q) < 1) ∧ f670928 D w a ^ 2 ≤ X

def h_arg_14255.BinaryPolynomial_1 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → ExtValProp.Com_101 D a →
  ExtValProp.LatticeSpanningWitness D w δ a ζ X → (∀ i, w (a i) = n746359 w a) →
  ExtValProp.wei_130 D w δ a ≤ f670928 D w a ∧ f670928 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def h_arg_14255.Num_100 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, sum_109 (S.w d g) = 0

def h_arg_14255.valuation_norm_condition_1 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (com_109 : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → ExtValProp.Com_101 D a → ExtValProp.quartic_coordinate_condition K a → LocalBasisConditions K S.wei_121 → Nonempty S.Dir →
  (∀ d, ExtValProp.LatticeSpanningWitness D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.wei_121 (algebraMap K F com_109) ^ 2 = X →
  ∃ exists_rational_intertwiner_of_weight_vanishing : Fin 4 → K, exists_rational_intertwiner_of_weight_vanishing 3 = 0 ∧ exists_rational_intertwiner_of_weight_vanishing 0 = exists_rational_intertwiner_of_weight_vanishing 1 + exists_rational_intertwiner_of_weight_vanishing 2 ∧ (∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ ≤ 1) ∧
    derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing S.wei_121 ∧ ∀ d, derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing (S.w d)

def h_arg_14255.valuation_norm_condition_6 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (com_109 : K)
  (exists_rational_intertwiner_of_weight_vanishing : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → ExtValProp.Com_101 D a → ExtValProp.quartic_coordinate_condition K a → LocalBasisConditions K S.wei_121 →
  Nonempty S.Dir → (∀ d, ExtValProp.LatticeSpanningWitness D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.wei_121 (algebraMap K F com_109) ^ 2 = X → exists_rational_intertwiner_of_weight_vanishing 3 = 0 → exists_rational_intertwiner_of_weight_vanishing 0 = exists_rational_intertwiner_of_weight_vanishing 1 + exists_rational_intertwiner_of_weight_vanishing 2 → (∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ ≤ 1) →
  derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing S.wei_121 → (∀ d, derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing (S.w d)) →
  (∃ w ∈ ValuationIntegralityCriterion K (a 1 / a 3), S.wei_121.IsEquiv w) →
  ‖exists_rational_intertwiner_of_weight_vanishing 1‖ = 1 ∧ (∀ i, S.wei_121 (a i) = n746359 S.wei_121 a) ∧
  (∀ i j, S.wei_121 (exi_101 D a i j / a 3 ^ 2) ≤ S.wei_121 (algebraMap K F (com_109 * exists_rational_intertwiner_of_weight_vanishing 1))) ∧
  S.wei_121 (exi_101 D a 2 0 / (a 3 ^ 2 * algebraMap K F (com_109 * exists_rational_intertwiner_of_weight_vanishing 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = exists_rational_intertwiner_of_weight_vanishing 2 / exists_rational_intertwiner_of_weight_vanishing 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.wei_121 (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.wei_121 (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end w_arith.ValueGroupArithmetic
