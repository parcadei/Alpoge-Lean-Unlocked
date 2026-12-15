import P.VanishingOfOppositeLinearForms_M23309

namespace w_arith.E.MultiplicativeMajorantFamily
open NumberField IsDedekindDomain

def abc_height_div_eq_log_of_coprime : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcStatement_1.ht ((a : ℚ) / c) = Real.log c

def dedekind_extension_condition_39 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def rat_prime_abs_norm_injective : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def dedekind_field_condition_21 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcStatement_1.logarithmicRadical_1 ((a : ℚ) / c) ≤ Real.log (AbcStatement_1.naturalRadical_1 (a * b * c))

def dedekind_extension_property_3 : Prop := dedekind_extension_condition_39 → rat_prime_abs_norm_injective → dedekind_field_condition_21

def dedekind_norm_condition_13 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcStatement_1.EtaleSolution d ε A → AbcStatement_1.EtaleSolution d ε A'

def dedekind_residue_condition_3 : Prop :=
  abc_height_div_eq_log_of_coprime → dedekind_field_condition_21 → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcStatement_1.EtaleSolution 1 ε A → AbcStatement_1.NaturalInequalityAt_1 ε ((3 ^ A : ℕ) : ℝ)

end w_arith.E.MultiplicativeMajorantFamily
