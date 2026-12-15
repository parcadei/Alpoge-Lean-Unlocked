module
public import P.DiscriminantBound_M84351
public import P.ExistsPrimeOutsideLogBoundedSet_M75657

@[expose] public section

namespace Corollaries_1

theorem number_field_prime_criterion_2 : modular_integrality_condition := by
  intro K _ _ S S₀ hS h_loc_5334 hsum
  obtain ⟨_, _, _, l, hl, h_mem_1551, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    discriminant_bound_and_prime_avoidance (K := K) hS h_loc_5334 hsum
  exact ⟨l, hl, h_mem_1551, hlb, q, hq, hlq, hnorm⟩

end Corollaries_1
