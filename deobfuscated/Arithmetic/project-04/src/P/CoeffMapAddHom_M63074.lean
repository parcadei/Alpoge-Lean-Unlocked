import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

section map_coefficients_additive
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def map_coefficients_additive (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_map_add_hom_1 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (map_coefficients_additive ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [map_coefficients_additive, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem map_coefficients_add (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    map_coefficients_additive ℓ (F + G) = map_coefficients_additive ℓ F + map_coefficients_additive ℓ G := by
  ext b
  simp [coeff_map_add_hom_1]

private theorem map_coefficients_monomial_1 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    map_coefficients_additive ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_map_add_hom_1, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem map_coefficients_base_mul (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    map_coefficients_additive ℓ (map (algebraMap K L) F * G) = F * map_coefficients_additive ℓ G := by
  classical
  ext b
  rw [coeff_map_add_hom_1, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_map_add_hom_1, ← Algebra.smul_def, map_smul, smul_eq_mul]

end map_coefficients_additive

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem polynomial_transform_constant (R : Type) [Field R] (c : R) : disjoint_average_norm_dist_bounds p dep R (C c) = C c := by
  rw [disjoint_average_norm_dist_bounds, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem map_universal_polynomial_constant (l : ι) :
    map (algebraMap K L) ((exists_universal_support_polynomial p dep K l).coeff 0) = (exists_universal_support_polynomial p dep L l).coeff 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem map_average_polynomial (g : MvPolynomial ι K) :
    map (algebraMap K L) (disjoint_average_norm_dist_bounds p dep K g) = disjoint_average_norm_dist_bounds p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [disjoint_average_norm_dist_bounds, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [disjoint_average_norm_dist_bounds, aeval_X, map_pow, map_universal_polynomial_constant]

omit [Fact p.Prime] in
private theorem linear_map_average_polynomial (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    map_coefficients_additive ℓ (disjoint_average_norm_dist_bounds p dep L h) = disjoint_average_norm_dist_bounds p dep K (map_coefficients_additive ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [map_coefficients_monomial_1, e L c, e K (ℓ c), map_mul, map_mul, polynomial_transform_constant, polynomial_transform_constant]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← map_average_polynomial, mul_comm, map_coefficients_base_mul, ← monomial_zero', map_coefficients_monomial_1, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, map_coefficients_add, hf, hg, map_coefficients_add, map_add]

private theorem map_coefficients_mem_threshold_ideal (ℓ : L →ₗ[K] K) {c : ℝ} {Q : Pol_101 K dep} {x : Pol_101 L dep}
    (hx : x ∈ polynomial_threshold_ideal p c (map (algebraMap K L) Q)) : map_coefficients_additive ℓ x ∈ polynomial_threshold_ideal p c Q := by
  suffices h : ∀ G : Pol_101 L dep, map_coefficients_additive ℓ (G * x) ∈ polynomial_threshold_ideal p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [differential_relation_under_embedding, mul_comm, map_coefficients_base_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show map_coefficients_additive ℓ (0 : Pol_101 L dep) = 0 by ext b; simp [coeff_map_add_hom_1]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, map_coefficients_add]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem polynomial_action_condition_holds : polynomial_action_condition_1 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_le_479
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ weighted_polynomial_subspace p _ L 1 γ := by
    rw [weighted_polynomial_subspace, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_le_479
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨map_coefficients_additive ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_map_add_hom_1, e]
    rfl
  · rw [coeff_map_add_hom_1, e, map_zero]
  · rw [← linear_map_average_polynomial]
    exact map_coefficients_mem_threshold_ideal ℓ hmem

end w_arith.MultivariatePolynomialCoefficients
