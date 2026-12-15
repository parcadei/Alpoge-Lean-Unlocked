import P.ReductionAndAtlasHypotheses_M18148
import P.ContinuousAtGramOfCoordinates_M76037

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Topology

namespace ProjectiveVarieties_1
namespace PolynomialCoefficients_12
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem generated_ideal_base_change (G : J → is_polynomial_map N A) : gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) = (gen G).map (map φ : is_polynomial_map N A →+* is_polynomial_map N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem series_evaluation_base_change_iff (G : J → is_polynomial_map N A) (x : Fin N → K) : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) ψ x ↔ power_series_evaluation_condition (gen G) (ψ.comp φ) x := by
  rw [generated_ideal_base_change]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : is_polynomial_map N A →+* is_polynomial_map N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem mem_tangent_base_change_iff (G : J → is_polynomial_map N A) (x w : Fin N → K) (h : w ∈ tangent_1 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) ψ x) : w ∈ tangent_1 (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((generated_ideal_base_change φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : ValuativeRankOneBounds} (P : CompatibleCoordinateModel σ A)

theorem base_change_eval (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.eval_eq_zero_of_aeval_eq_zero_of_indep φ).field_range_le_of_ratios_generate ψ β x i = P.field_range_le_of_ratios_generate (ψ.comp φ) β x i :=
  funext fun j => by simp only [CompatibleCoordinateModel.field_range_le_of_ratios_generate, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map]

theorem gram_form_pushout (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.eval_eq_zero_of_aeval_eq_zero_of_indep φ).gram_form_eq_quadratic_of_sum ψ β x w = P.gram_form_eq_quadratic_of_sum (ψ.comp φ) β x w := by
  simp only [CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem adic_pushout_compatibility {G : J → is_polynomial_map σ.N A} {G' : J' → is_polynomial_map σ.N' A} (h : HomogeneousCoordinateCompatibility G G' P) : HomogeneousCoordinateCompatibility (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (eval_eq_zero_of_aeval_eq_zero_of_indep φ G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.eval_eq_zero_of_aeval_eq_zero_of_indep φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.homogeneous_system_of_integral_extension K (ψ.comp φ) x ((series_evaluation_base_change_iff φ ψ G' x).1 o)
  simp only [e, base_change_eval, gram_form_pushout, series_evaluation_base_change_iff]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => mem_tangent_base_change_iff φ ψ G' x _ (t c)⟩⟩⟩

theorem padic_etale_realization {n d a b : ℕ} {G : J → is_polynomial_map N A} (h : polynomial_family_bounds n d a b G) : polynomial_family_bounds n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem coeff_derive_coefficients {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : is_polynomial_map N A) (α : Fin N →₀ ℕ) : (derive_coefficients D F).coeff α = D (F.coeff α) := by
  simp only [derive_coefficients, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end PolynomialCoefficients_12

theorem arithmetic_scheme_of_reduction_atlas : ReductionAndAtlasHypotheses → separated_basis_arithmetic_scheme_condition := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : is_polynomial_map N A), generated_degree_family_condition U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨PolynomialCoefficients_12.padic_etale_realization hG, nondegenerate_matrix_conditions.theta_coordinate_products o.toRadicalModuleHypotheses G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v wed_100 => ?_⟩,
    fun σ G G' P h h' hP => ⟨nondegenerate_matrix_conditions.theta_coordinate_products o.toRadicalModuleHypotheses G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, nondegenerate_matrix_conditions.theta_coordinate_products o.toRadicalModuleHypotheses G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => PolynomialCoefficients_12.adic_pushout_compatibility _ P hP⟩⟩
  funext j
  ext α
  simp only [has_deriv_at_matrix_subst, differentiable_on_fderiv_apply, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    PolynomialCoefficients_12.coeff_derive_coefficients, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact wed_100 _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun exists_weighted_homogeneous_monic_relation => hα ?_
      rw [bounded_family_indices, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans exists_weighted_homogeneous_monic_relation, Finset.subset_univ _⟩
    simp [h0]

end ProjectiveVarieties_1
