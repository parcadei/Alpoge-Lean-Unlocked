import P.ExistsIntermediateFieldWithIndepGenera_M57783
import P.ExistsEquivariantTensorCoefficients_M03019
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem algebraic_adjoin_of_subset (h : eventual_valuation_property P) (k : ∀ p V, P p V → Q p V) : eventual_valuation_property Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem eventual_valuation_of_forall_1 (k : ∀ p V, P p V) : eventual_valuation_property P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem eventual_valuation_forall {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, eventual_valuation_property (P i)) : eventual_valuation_property fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem eventual_valuation_and_1 (h : eventual_valuation_property P) (k : eventual_valuation_property Q) : eventual_valuation_property fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : CompatibleLevelOperators} (m : T.PadicComplexRealization) {f : T.R}
theorem subring_mem_of_generators (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : Alg_100, eventual_valuation_property fun _ V => algebraMap Alg_100 T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : eventual_valuation_property fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => eventual_valuation_property fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => algebraic_adjoin_of_subset (eventual_valuation_and_1 a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => algebraic_adjoin_of_subset (eventual_valuation_and_1 a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact eventual_valuation_of_forall_1 fun _ V => z V i
theorem integral_mem_local_ring (f : T.R) : eventual_valuation_property fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  refine algebraic_adjoin_of_subset (eventual_valuation_forall fun n : P.support => subring_mem_of_generators m (m.A · ⊤) (fun c => algebraic_adjoin_of_subset (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.derivation_variable_mem_supported)
    (fun V => m.coordinate_mem_of_irreducible_chart V) (c n).1) fun _ V k => m.sum_smul_div_pow_mem.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, is_integral_of_monic_eval_eq_zero _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem eval_lift_eq_eval_smul (L : SeparatingLevelCoordinates T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.transfer_invariant_valuation_predicate f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem weighted_monomial_mem (exists_subst_hom_preserving_constant : parabolic_automorphism_condition) : tagged_matrix_inverse_separation_condition := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ eval_lift_eq_eval_smul L h f)
    refine (congrArg _ (exists_subst_hom_preserving_constant T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [linear_coeff_subst fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, substitution_const, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.compare_compatible_matrix_images i.2)
  obtain ⟨A, l, fx⟩ := m₁.valuation_polynomial_estimate_of_field_hypotheses u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.compare_compatible_matrix_images c * 1) ^ N from
    (m₁.inv_product_pos_and_le_inv_mul_pow l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.local_orbit_comparison y
      obtain ⟨c, k, z⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((eval_lift_eq_eval_smul L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.auxiliary_bound_of_tangent_identity (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine algebraic_adjoin_of_subset (eventual_valuation_and_1 (eventual_valuation_forall fun i : _ × m.κ => integral_mem_local_ring m₁ (L.lam i.1 (m.z i.2))) (eventual_valuation_forall fun i : _ × _ => integral_mem_local_ring m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.generated_subring_le (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.top_bound_le_subgroup_bound bot_le (m₁.derivation_variable_mem_supported h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.sum_smul_div_pow_mem.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.sum_smul_div_pow_mem.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.sum_smul_div_pow_mem.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => mul_submatrix_cols V (eval_mem_of_generators_mem h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (is_unit_at_iff_valuation_eq_one V (eval_mem_of_generators_mem h (k _ _ (m.mem_submonoid_of_conjugate_period_lattice V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.monomial_degree_condition _)).2, z, m.common_positive_degree.2 _ i.2.2, zero_pow m.common_positive_degree.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => eval_lift_eq_eval_smul L (t := .mk0 _ n) rfl _ ▸ eval_mem_of_generators_mem h (a (_, j)), _, i.2.2, eval_lift_eq_eval_smul L (t := .mk0 _ n) rfl _ ▸ w⟩

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
