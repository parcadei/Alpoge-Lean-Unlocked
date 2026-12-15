import Mathlib

namespace int_106.Int_102

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end int_106.Int_102
