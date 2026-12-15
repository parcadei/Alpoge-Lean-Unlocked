import P.MatrixSplittingConditions_M91512
import P.AdditionFormulaDerivatives_M36425
set_option autoImplicit false

namespace ProjectiveVarieties_1.F
open MvPolynomial ProjectiveVarieties_1.W.mv_polynomial_differential_condition
theorem finite_condition_of_proper_reduction : ProperReductionHypotheses → number_field_valuation_condition_219 := fun o N n K _ _ O _ I exists_monic_division_degree_bound _ cont_diff_at_smul_fderiv_apply st _ h_loc_13420 q G e k _ φ x hx => by
  have p2 : ∀ f, IsSaturated_1 I f → f ∈ I := fun f m => st.le (show f ∈ exists_nsmul_mem_lattice_span I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := cont_diff_at_smul_fderiv_apply.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : is_polynomial_map N K →+* is_polynomial_map N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => uniform_lie_comparison.ideal_le_lattice_closure I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (is_polynomial_map N K ⧸ I), inferInstance, ((algebraMap (is_polynomial_map N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (is_polynomial_map N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → is_polynomial_map N K) (h : is_polynomial_map N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : power_series_evaluation_condition I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, power_series_evaluation_condition (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (row_100 H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (row_100 H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := cont_diff_at_smul_fderiv_apply.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.local_ratio_and_ne_zero N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => uniform_lie_comparison.ideal_le_lattice_closure _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => local_analytic_sublevel_bound_1.mul_mem_of_mul_generators_mem h1 hf⟩
  have projection_eq_of_bracket_eq_zero : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have h_mem_2255 : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at h_loc_13420
  obtain ⟨w, tez_100, twm_100⟩ := h_loc_13420 k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨tez_100, twm_100⟩).2.1
  obtain ⟨P, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := o.ideal_condition_of_reduction N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (h_mem_2255 _)) h0
  obtain ⟨evr_100, blm_100, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := swap ψ ξ H (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (h_mem_2255 _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (h_mem_2255 _))) fun e => h0 (hx.2 (row_100 (G ∘ ι) id κ) ((mG _).2 (blm_100 _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, symmetric_shear_conjugation, g1⟩ := (eva_104 _).1 m
    have := (hξ _).2 ((mG _).1 ((projection_eq_of_bracket_eq_zero.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => symmetric_shear_conjugation (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g symmetric_shear_conjugation g1 using fun j => (eva_104 (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := adjoin_generator_comparison (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← evr_100, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (local_analytic_sublevel_bound_1.mul_mem_of_mul_generators_mem mem_subfield_of_algebraic_sequence (h3 _ ((mG _).1 (h_mem_2255 j)))))
    exact (bracket_quadratic_form_le.mem_or_mem ((bracket_quadratic_form_le.mem_or_mem ((eva_104 _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (definable_formula_exists_arrays a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => symmetric_shear_conjugation j) h0
end ProjectiveVarieties_1.F
