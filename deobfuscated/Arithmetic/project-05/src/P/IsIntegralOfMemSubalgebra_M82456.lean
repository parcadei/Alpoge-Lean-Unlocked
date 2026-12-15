module
public import P.UniformGrowthOfHeightAndSpecialization_M66073
public import P.DerivationsOfTranscendenceBasis_M12838
public import P.RankPreservingEvaluationBound_M21616
public import P.ValuationEqOneOfOffBoundary_M85986
public import P.ExistsValuationParameter_M55220

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField Corollaries_1.Curves_1 w_arith.tower_pairing_criterion

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem is_integral_of_mem_subalgebra_3 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem valuation_mul_derivative_lt_one (𝓑 : Med_100 k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have trace_bound_of_entry_bounds := 𝓑.transcendental
  have exc_101 : 𝓑.t ≠ 0 := trace_bound_of_entry_bounds.ne_zero
  obtain ⟨π, hπ⟩ := different_ideal_condition_holds_1 k K 𝓑.t trace_bound_of_entry_bounds hfin O hO ⟨𝓑.t, ht⟩
  have h_loc_16369 : Transcendental k π := different_ideal_condition_4.transcendental_of_uniformizer hO hπ
  have h_finite_96 : FiniteDimensional k⟮π⟯ K := uniformizer_derivative_integral.finite_dimensional_change_parameter trace_bound_of_entry_bounds hfin h_loc_16369
  have h_loc_18241 : Transcendental k 𝓑.t⁻¹ := fun h => trace_bound_of_entry_bounds (IsAlgebraic.inv_iff.1 h)
  have h_finite_109 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [tower_pairing_reduction.adjoin_inv_eq]; exact hfin
  have h_mem_1530 : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ exc_101).1 h1
  have over_object : DifferentialPointConfiguration k K 𝓑.t⁻¹ X O := ⟨hO, h_mem_1530, by rwa [aeval_X]⟩
  have h_loc_2301 := (different_ideal_property uniformizer_derivative_integral_holds k K 𝓑.t⁻¹ X O π h_loc_18241 h_finite_109 irreducible_X over_object hπ).1
  have h_loc_14607 := dedekind_different_ideal_condition.kaehler_differential_eq_smul trace_bound_of_entry_bounds
    (dedekind_different_ideal_condition.differential_ne_zero_and_spans h_loc_16369).1 u
  have h_loc_9478 := dedekind_different_ideal_condition.kaehler_differential_eq_smul trace_bound_of_entry_bounds
    (dedekind_different_ideal_condition.differential_ne_zero_and_spans h_loc_18241).1 π
  have hau := uniformizer_derivative_integral_holds k K 𝓑.t trace_bound_of_entry_bounds hfin O π hO hπ u hu
  set a := polynomial_pair_eval k K π u
  set b := polynomial_pair_eval k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_loc_14607
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_loc_9478
  have spe_100 : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.derivation_eq, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau h_loc_2301)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, spe_100, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem valuation_mul_parameter_lt_one (𝓑 : Med_100 k K) {s : K} (hs : plane_parametrization_condition k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have homogeneous_pred : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.derivation_eq]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (tower_pairing_reduction.smul_differential_mem_span hs O hO)
    rwa [homogeneous_pred] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using valuation_mul_derivative_lt_one             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem linear_independent_gen_pow_smul (𝓑 : Med_100 k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (tower_pairing_reduction.independent_powers_transcendental 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem unique_nontrivial_degree (𝓑 : Med_100 k K) (hsub : Subsingleton 𝓑.sta_100) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.sta_100) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def period_matrix_index (𝓑 : Med_100 k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem injective_of_subsingleton_indices (𝓑 : Med_100 k K) (hsub : Subsingleton 𝓑.sta_100) : Function.Injective (period_matrix_index 𝓑) := by
  intro l l' h
  unfold period_matrix_index at h
  by_cases h0 : l = 0 <;> by_cases h_loc_23187 : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases h_loc_21736 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact unique_nontrivial_degree 𝓑 hsub h0 h_loc_23187 h1 h_loc_21736
    | exact (h0 h.symm).elim
    | exact (h_loc_23187 h).elim
    | skip

theorem exists_integral_generators (𝓑 : Med_100 k K) (hsub : Subsingleton 𝓑.sta_100) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have exc_101 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have com_102 : ∀ l, F (period_matrix_index 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold period_matrix_index
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.pow_zero_eq]
  refine ⟨F ∘ period_matrix_index 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((linear_independent_gen_pow_smul 𝓑).comp _ (injective_of_subsingleton_indices 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [com_102]
  · simp only [Function.comp_apply, com_102]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨is_integral_of_mem_subalgebra_3 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self exc_101]; exact isIntegral_one⟩
    · refine ⟨tower_pairing_reduction.basis_element_integral 𝓑 l, ?_⟩
      have := tower_pairing_reduction.scaled_omega_integral_at_infinity 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact is_integral_of_mem_subalgebra_3 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem valued_field_condition_17 : reduction_at_place_of_model_hypotheses := by
  intro _ hSE differential_condition h_mem_2241 k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, eval2_smul_of_is_homogeneous⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.sta_100
  · exact Or.inl (exists_integral_generators 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (h_mem_2241 k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (differential_condition k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => tower_pairing_reduction.smul_differential_mem_span (eval2_smul_of_is_homogeneous _) O hO
    · exact valuation_mul_parameter_lt_one 𝓑 (eval2_smul_of_is_homogeneous _) hO ht

end w_arith.Deduction_1.RationalValues_1
