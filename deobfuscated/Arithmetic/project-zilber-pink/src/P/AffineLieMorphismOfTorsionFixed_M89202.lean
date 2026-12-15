import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ExistsBoundedDegreeMap_M03439
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.residue_comparison_index_condition
open RankedValueSpace
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem affine_lie_morphism_of_torsion_fixed (el : polynomial_integrality_principle) (hp : p.Prime) (h : comm_ring_condition p S) {η : R →+* S} (e : ring_hom_condition_1 p η) : AffineLieMorphism p η :=
  exists_unique_quotient_lift fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem ring_condition_of_etale_quotient {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = differential_lie_comparison_reindex p S) {f : R ⧸ differential_lie_comparison_reindex p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : ring_hom_condition_1 p η :=
  quotient_compatibility_of_ker_eq mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : polynomial_integrality_principle) (ex : uni_109) (hp : p.Prime) (h : comm_ring_condition p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ differential_lie_comparison_reindex p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), action_order_condition p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = differential_lie_comparison_reindex p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := exists_bounded_degree_map hp (affine_lie_morphism_of_torsion_fixed el hp pa (ring_condition_of_etale_quotient s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, ring_condition_of_etale_quotient s k e c⟩, s, k, c⟩

theorem derivation_of_leibniz_1 (el : polynomial_integrality_principle) (ex : uni_109) : theta_integrality_condition := by
  refine ⟨fun p R S O _ _ _ η hp pa exists_unique_adic_variable_lift φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (differential_lie_comparison_reindex p O)
    obtain ⟨f, e, c⟩ := id exists_unique_adic_variable_lift
    have admissible_of_bounded_matrix_tests : RingHom.ker ((mk (differential_lie_comparison_reindex p O)).comp x) = (differential_lie_comparison_reindex p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := exists_lift_of_prime_comap e c ((mk (differential_lie_comparison_reindex p O)).comp x) Q (h.trans admissible_of_bounded_matrix_tests.symm) (fun _ u => admissible_of_bounded_matrix_tests.ge (exists_vector_pair_of_map x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (exists_vector_pair_of_map x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := affine_lie_morphism_of_torsion_fixed el hp pa exists_unique_adic_variable_lift q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (differential_lie_comparison_reindex p O)
  let := Ideal.Quotient.field (differential_lie_comparison_reindex p S)
  refine bounded_generated_family_transfer i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    action_order_condition p ψ χ γ → action_order_condition p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := affine_lie_morphism_of_torsion_fixed el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := exists_rescaled_parameter_bounds e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, adjoint_commutator_estimate l v.1.2 a.2.2.1 v.2.2.1 w, ring_condition_of_etale_quotient s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' wed_100⟩
  have t1 := congrArg γ wed_100
  have t2 := congrArg γ' wed_100
  have matrix_submodule_bound_combined : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, matrix_submodule_bound_combined, h T χ γ γ' g g' t]

end finite_scale_index.period_coordinate_list.residue_comparison_index_condition
