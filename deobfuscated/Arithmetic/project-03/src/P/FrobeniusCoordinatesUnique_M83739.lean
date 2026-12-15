module
public import P.SumEqSingleOfEqNeutral_M32709

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

section ResidueDerivationData_1

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [Mie_100 k F] in
private theorem frobenius_coordinates_unique {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : prime_progression p y h = c := by
  unfold prime_progression
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [Mie_100 k F] in
private theorem trace_pow_char {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem trace_field_shift {x : F} (hx : valuation_tuple_condition k x) [Mie_100 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : valuation_tuple_condition k w) (h_loc_15996 : valuation_tuple_condition k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (field_shift p (w : F) h) = field_shift p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := exists_unique_frobenius_expansion p h_loc_15996 h
  have hcx : prime_progression p (w : F) h = c :=
    frobenius_coordinates_unique p (exists_unique_frobenius_expansion p h_loc_15996 h) hc
  have trace_bound_of_entry_bounds : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_pow_char, mul_comm]
  have hu := exists_unique_frobenius_expansion p hwK (Algebra.trace k⟮x⟯ F h)
  unfold field_shift
  rw [frobenius_coordinates_unique p hu trace_bound_of_entry_bounds, hcx]

end ResidueDerivationData_1

end IntermediateFieldArithmetic
