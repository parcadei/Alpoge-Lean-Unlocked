import P.ExistsResidueSpecialization_M93374
import P.ExistsUniformTraceBound_M06476
import P.MapAevalEqZeroOfKerLe_M94108

namespace int_106

open NumberField
section
variable {F : Equ_100} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem prime_ring_property_of_le {m m' : ℕ} {g : RingAut Alg_100} (h : automorphism_level_condition m' g) (hm : m ≤ m') :
    automorphism_level_condition m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end int_106
