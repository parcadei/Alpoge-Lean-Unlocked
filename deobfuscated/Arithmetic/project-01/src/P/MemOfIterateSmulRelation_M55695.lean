import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsIntermediateFieldWithIndepGenera_M72272
import P.ExistsBoundedLocalIdealExpansion_M47885
import P.ExistsExponentialCountingParameters_M85387
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.B Set
namespace level_subgroup
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (is_polynomial_map N K)} {G : Fin q → is_polynomial_map N K}

theorem move_mul_subst_condition (o : DedekindValuationHypotheses) {g : GL (Fin N) K} (s : polynomial_ideal_family_condition D (move g I) G) (h : GL (Fin N) K) :
    polynomial_ideal_family_condition D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : is_polynomial_map N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : is_polynomial_map N K →ₐ[K] is_polynomial_map N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem plane_curve_valuation_transfer (s : polynomial_ideal_family_condition D I G) (m : GL (Fin q) K) : polynomial_ideal_family_condition D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem admissible_polynomial_family_estimate {g : Matrix (Fin N) (Fin N) ℚ} (h : has_dyadic_right_inverse_and_entries g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × bounded_family_indices N D → K} (h : exi_113 (universal_polynomial_component N D q) y = exi_113 (universal_polynomial_component N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × bounded_family_indices N D → K) i, (exi_113 (universal_polynomial_component N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (PolynomialLifting.map_polynomial_of_coefficients (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((ValuedPolynomialMaps.eval_two_relation_of_algebraic_coefficients _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → is_polynomial_map N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : DedekindValuationHypotheses)
include o
theorem con_101 [Fintype ι] (fb : valuation_unit_test_condition) (sum_vanishes_iff_on_uniqueness_sets : polynomial_value_compatibility_transfer) (lo : polynomial_tuple_of_value_compatibility) (group_action_of_lie_data : ideal_polynomial_relation_specialization) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, Num_100 ψ O y ↔ polynomial_family_valuation_bound_1 (N - (n + 1)) O (exi_113 U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, WeightFiltrationSplitting y y' → aeval y' u ≠ 0 → ¬ bounded_family_with_general_type_model n D (exi_113 U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      polynomial_tuple_condition y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (is_polynomial_map (n + 1) K), ∀ y' : ι → K, WeightFiltrationSplitting y y' →
          aeval y' (u * u₀) ≠ 0 → bounded_family_with_general_type_model n D (exi_113 U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, ideal_polynomial_relation (exists_nsmul_mem_lattice_span (gen (exi_113 U y'))) z := by
  by_cases base_bound_of_witness : bounded_family_with_general_type_model n D (exi_113 U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.polynomial_spec N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => base_bound_of_witness (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := base_bound_of_witness
  obtain ⟨pt, -, -, up⟩ := o.finite_field_condition_10 N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, euler_derivation_extension⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, h_loc_21154, transfer_definable_iff_from_distinguished_model, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial euler_derivation_extension
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (sum_vanishes_iff_on_uniqueness_sets E _ s p m y ψ τ π top ind h_loc_21154 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O (exi_113 U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := group_action_of_lie_data N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j lift_compatibility_of_intertwining euler_derivation_extension).1 (euler_derivation_extension.2.2.trans g2) transfer_definable_iff_from_distinguished_model
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem mem_of_iterate_smul_relation {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (weighted_polynomial_degree : ∀ y y' : ι → K, exi_113 U y = exi_113 U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, exi_113 U (eventually_analytic_orbit_relation a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (exi_113 U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : polynomial_ideal_family_condition D (move g I) (exi_113 U y)) :
    (∀ γ ∈ rational_block_set N q, ∃ g, polynomial_ideal_family_condition D (move g I) (exi_113 U (eventually_analytic_orbit_relation a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, polynomial_ideal_family_condition D (move g I) (exi_113 U y')) → ∃ γ, y' = eventually_analytic_orbit_relation a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', h_loc_505⟩ => ?_⟩
  · obtain ⟨h, e⟩ := admissible_polynomial_family_estimate (K := K) hγ.1
    obtain ⟨m, e'⟩ := admissible_polynomial_family_estimate (K := K) hγ.2
    have := plane_curve_valuation_transfer (move_mul_subst_condition o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := move_mul_subst_condition o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (exi_113 U y' j)).2 ((h_loc_505 _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, weighted_polynomial_degree _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end level_subgroup

attribute [local irreducible] universal_polynomial_component bounded_family_indices in
theorem intermediate_field_ideal_of_valuation_hypotheses : DedekindValuationHypotheses → valuation_unit_test_condition → polynomial_value_compatibility_transfer → polynomial_tuple_of_value_compatibility → absolute_value_field_hypothesis → universal_polynomial_family_action → uniform_moved_ideal_presentation → ideal_polynomial_relation_specialization → finite_ideal_relation_cover := by
  intro o fb sum_vanishes_iff_on_uniqueness_sets lo of is_term_eval_section lb group_action_of_lie_data N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := is_term_eval_section N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (is_polynomial_map (n + 1) K) (fun y => bounded_family_with_general_type_model n D (exi_113 (universal_polynomial_component N D q) y))
    (fun y χ => ideal_polynomial_relation (exists_nsmul_mem_lattice_span (gen (exi_113 (universal_polynomial_component N D q) y))) χ) fun E _ _ y top => level_subgroup.con_101 o fb sum_vanishes_iff_on_uniqueness_sets lo group_action_of_lie_data hom top ((ha E).2 y).1
  refine ⟨c, fun I g_of_lefschetz_and_symmetric_operators => ?_⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := lb K T I g_of_lefschetz_and_symmetric_operators
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, admissible_weight_valuation_bound_1, r⟩ := hc {y | ∃ g, polynomial_ideal_family_condition D (move g I) (exi_113 (universal_polynomial_component N D q) y)}
    ⟨fun y h => h.elim fun g sd => level_subgroup.mem_of_iterate_smul_relation o (fun _ _ => level_subgroup.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := exists_square_decomposition_of_quartic O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at admissible_weight_valuation_bound_1
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, prime_local_pairing_lower_bounds.aeval_preserves_congruence o.move admissible_weight_valuation_bound_1, r⟩

end ProjectiveVarieties_1.D
