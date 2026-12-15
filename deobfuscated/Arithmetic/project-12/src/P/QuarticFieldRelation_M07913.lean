import P.FermionicVacuumRelationsHold_M70719

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

namespace GradedFractionGenerators
variable {κ : Type} [Field κ] {G : GradedFractionGenerators κ}

theorem quartic_field_relation {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (h_loc_16674 : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ mem_level_three_of_related ∈ G.C, u = mem_level_three_of_related ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = mem_level_three_of_related ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low ht (g := (s + s' * t) ^ 4) (by hh) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low ht (g := (s ^ 2 + s) ^ 4) (by hh) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := presentation_support_restriction (top_self_pow 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by hh)
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two)
  have spe_100 : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := exists_bounded_local_ideal_expansion ht (top_self_pow 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by hh)
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two) (by norm_num)
  have h_loc_24123 : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by c2 two, spe_100
  have finite_prime_condition_of_max_valuation_diff := exists_bounded_local_ideal_expansion ht (top_self_pow 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by hh)
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by hh)
    (by c2 two, t ^ 6 * h_loc_24123 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_loc_16674) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, h_loc_24123, ?_⟩
  c2 two, t ^ 4 * finite_prime_condition_of_max_valuation_diff + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_loc_16674
end GradedFractionGenerators

end w_arith.ValueGroupArithmetic
