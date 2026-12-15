import P.TranslatedFrame_M84806

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100

abbrev finite_coordinate_type (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ FiniteRelationWitnesses (Fin g) 4

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m g k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {u : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))}

noncomputable def mem_and_valuation_lt_one_of_specialization (Z : PeriodCoverData c u k) (a : V (Fin g)) : finite_coordinate_type g m → ℂ :=
  Sum.elim (fun p => Z.embedding_comparison_of_local_bounds p.1 a * Z.embedding_comparison_of_local_bounds p.2 a ^ 63) (exi_110 4 Z.Ω (4 • a))

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
