import P.BinaryMapPointCondition_M03585

set_option autoImplicit false

namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def erdos_szemeredi_conjecture : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
    (∀ x ∈ T, binary_map_height f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def binary_map_point_card_bound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
    (∀ x ∈ T, binary_map_point_condition f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def elliptic_torsion_finset_card_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def binary_map_height_lower_bound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (x : Option K),
    ¬ binary_map_point_condition f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ binary_map_height f x

end ArithmeticPolynomial_2
