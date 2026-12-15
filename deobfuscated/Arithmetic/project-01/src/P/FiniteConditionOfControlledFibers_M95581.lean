import P.WittCoordinateLift_M74378
import P.TrdegOfIndependentCoordinatePolynomial_M03371

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialSpecialization_8
open MvPolynomial Filter Ana_100.A

theorem finite_condition_of_controlled_fibers (group_preserves_bilinear_form : intermediate_field_continuity) (cut : polynomial_degree_condition_11) (cm : Ana_100.ControlledFiberMap.prime_refinement_and_cone_variety_cover) : polynomial_substitution_condition_20 := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, constantZero_1, _, hB⟩, lt, h⟩ => by
  let I : Ideal (PadicComplexValuation ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have mem_prime_ideal_iff_dvd : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := linear_dependence_of_minpoly_degree_bound π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (eval_bind_sum_elim π x A).symm.trans ((mem_prime_ideal_iff_dvd _).1 m x hx))).resolve_right constantZero_1
  obtain ⟨q, h_le_4971, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((mem_prime_ideal_iff_dvd P).2 m)
  have d' := (((group_preserves_bilinear_form ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → PadicComplexValuation ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (eval_bind_sum_elim π' y A).trans (z y m)⟩
  have var : RelationTerm q r := ⟨qp, trdeg_of_independent_coordinate_polynomials π q (fun A m => hw A (h_le_4971 m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ period_solution_locus q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, exists_monic_division_degree_bound⟩ := cut ι q r var x n
    obtain ⟨A, exists_preimage_of_mem_degree_zero, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((total_degree_bind_le_mul_1 π' l A₀).trans ((total_degree_le_of_dvd ((exists_monic_division_degree_bound A).1 m) exists_preimage_of_mem_degree_zero).trans t))).resolve_left
      (fun z => n0 ((eval_bind_sum_elim π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (h_le_4971 m))
    exact ne ((eval_bind_sum_elim π y A').trans (z y ⟨hy, v ((exists_monic_division_degree_bound A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end estimate_le_of_index_le.PolynomialSpecialization_8
