module
public import P.DedekindDifferentIdealCondition_M96168
public import P.ExistsFilteredSectionPair_M23781

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
namespace different_ideal_condition_4

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendence_degree_eq_one (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem transcendental_of_uniformizer {O : ValuationSubring K} {π : K} (hO : valuation_subring_condition_1 k K O)
    (hπ : is_uniformizer K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem kaehler_differential_eq_smul {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = polynomial_pair_eval k K t u • KaehlerDifferential.D k K t := by
  simp only [polynomial_pair_eval, h, ↓reduceDIte]
  exact h.choose_spec

theorem differential_eq_repr_smul (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end different_ideal_condition_4

open different_ideal_condition_4 in
theorem different_ideal_condition_3 : different_ideal_condition_4 := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have trace_bound_of_entry_bounds := transcendence_degree_eq_one t ht hfin
  obtain ⟨evaluate_at, hbt⟩ := valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds t ht
  obtain ⟨h_loc_22478, h_ne_zero_499⟩ := valuation_descent_condition_1.exists_filtered_section_pair trace_bound_of_entry_bounds π (transcendental_of_uniformizer hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ evaluate_at.ne_zero ()
  have h_loc_4188 : KaehlerDifferential.D k K π ≠ 0 := h_ne_zero_499 ▸ h_loc_22478.ne_zero ()
  have hq : KaehlerDifferential.D k K π = polynomial_pair_eval k K t π • KaehlerDifferential.D k K t :=
    kaehler_differential_eq_smul ⟨evaluate_at.repr _ (), hbt ▸ differential_eq_repr_smul evaluate_at _⟩
  have tan_101 : polynomial_pair_eval k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact h_loc_4188 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = polynomial_pair_eval k K π u • KaehlerDifferential.D k K π :=
    fun u => kaehler_differential_eq_smul ⟨h_loc_22478.repr _ (), h_ne_zero_499 ▸ differential_eq_repr_smul h_loc_22478 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * polynomial_pair_eval k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ tan_101]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / polynomial_pair_eval k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ tan_101]

end w_arith.tower_pairing_criterion
