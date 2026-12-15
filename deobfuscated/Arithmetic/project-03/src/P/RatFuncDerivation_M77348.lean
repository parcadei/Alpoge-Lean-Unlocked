module
public import P.FinrankAdjoinLeCardOfGaloisLabels_M69993
public import P.IffExistsBoundedBlockData_M40530
public import P.FgAdjoinAndIsTranscendenceBasis_M22873

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
variable (k) in
def valuation_tuple_condition (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [Mie_100 k F] in
variable (k) in
open Classical in
def rat_func_derivation (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def order_at_place (x : F) (P : PadicComplexValuation k F) : ℤ := P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u x)

variable (k) in
open Classical in
def relative_derivation_at (x : F) : Isr_100 k F :=
  if h : (Function.support fun P : PadicComplexValuation k F => order_at_place k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def power_span_1 (x : F) (n : ℕ) : Submodule k F := galois_double_theta_translate ((n : ℤ) • relative_derivation_at k x)

end IntermediateFieldArithmetic
