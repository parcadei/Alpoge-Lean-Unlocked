module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 WeierstrassCurve

private lemma curve_of_invariants_discriminant (A B : ℤ) : (curve_of_invariants A B).Δ = -16 * (weierstrass_invariant A B : ℚ) := by
  simp only [curve_of_invariants, weierstrass_invariant, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma conductor_eq_of_curve_data_eq (hinv : curve_prime_local_condition_1)
    {E E' : WeierstrassCurve ℚ} (h : szpiro_curve_data E = szpiro_curve_data E') :
    conductor_1 E = conductor_1 E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem weierstrass_prime_criterion_3 : weierstrass_valuation_condition_8 := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨h_loc_10644, hD, hX⟩
    refine ⟨curve_of_invariants A B, rfl, ?_, ?_⟩
    · rw [curve_of_invariants_discriminant]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B h_loc_10644 hD]
  · rintro ⟨A, B⟩ ⟨h_loc_10644, -, -⟩ ⟨A', B'⟩ ⟨h_loc_13533, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' h_loc_10644 h_loc_13533 h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, h_loc_10644, hD, nonvanishing_on_closed_ball_of_frequently⟩ := hex E hE
    refine ⟨(A, B), ⟨h_loc_10644, hD, ?_⟩, nonvanishing_on_closed_ball_of_frequently⟩
    rwa [← hfac A B h_loc_10644 hD, conductor_eq_of_curve_data_eq hinv nonvanishing_on_closed_ball_of_frequently]

end Corollaries_1.ConductorCount_1
