import P.SharpConductorHypotheses_M17918
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.E

theorem bounded_integral_relation_of_rational.exists_computable_phase_bound (o : SharpConductorHypotheses) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → is_polynomial_map N k} (s : polynomial_map_family_bound c G) (f : is_polynomial_map N k) :
    f ∈ exists_nsmul_mem_lattice_span (gen G) ↔ ∀ x, WittCoordinateLift G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem prime_of_sharp_conductor : SharpConductorHypotheses → primality_iff_polynomial_family_condition := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [is_prime_on_bounded_degree_products, ← bounded_integral_relation_of_rational.exists_computable_phase_bound o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((bounded_integral_relation_of_rational.exists_computable_phase_bound o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((bounded_integral_relation_of_rational.exists_computable_phase_bound o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end ProjectiveVarieties_1.C
