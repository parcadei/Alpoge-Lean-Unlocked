import P.SharpConductorHypotheses_M17918
import P.ExistsBaseCoordinatesOfGaloisStableLin_M77827
set_option autoImplicit false

namespace ProjectiveVarieties_1.C

theorem subfield_of_sharp_conductor : SharpConductorHypotheses → integral_arithmetic_bound := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.primitive_recursive id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.primitive_recursive _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.primitive_recursive _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.primitive_recursive _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => RingOfIntegers_1.prime_specialization_of_uniformizer o.traceDual o.hull l p⟩
end ProjectiveVarieties_1.C
