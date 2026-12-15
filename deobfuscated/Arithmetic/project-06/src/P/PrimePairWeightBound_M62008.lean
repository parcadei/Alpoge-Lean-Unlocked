import P.ExistsFiniteFiberOffExceptionalSet_M60383

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def prime_pair_weight_bound_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.prime_pair_weight_2 q a U U' ∧ A.B.prime_pair_weight_2 q a U U' ≤ log_residue_norm a * Con_101.rel U U'

def prime_pair_weight_triangle : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' h_arg_1029 : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_pair_weight_2 q a U h_arg_1029 ≤ A.B.prime_pair_weight_2 q a U U' + A.B.prime_pair_weight_2 q a U' h_arg_1029

def number_field_prime_hypothesis_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' V : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.B.prime_pair_weight_2 q a (U ⊔ U') V ≤ A.B.prime_pair_weight_2 q a U V + A.B.prime_pair_weight_2 q a U' V + A.B.prime_local_pairing q U U' ∧
    A.B.prime_pair_weight_2 q a V (U ⊓ U') ≤ A.B.prime_pair_weight_2 q a V U + A.B.prime_pair_weight_2 q a V U' + A.B.prime_local_pairing q U U' ∧
    prime_integral_weight q a * Con_101.rel U U' - A.B.prime_pair_weight_2 q a U U' ≤ A.B.prime_local_pairing q U U'

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
