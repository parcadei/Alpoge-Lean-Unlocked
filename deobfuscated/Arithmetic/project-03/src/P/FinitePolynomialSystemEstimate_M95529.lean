module
public import P.DerivationNeZeroOfTranscendental_M28986

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.IntegralIntermediateField_2
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_of_mem_adjoin_integral {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem integral_of_cleared_coefficients (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  integral_of_mem_adjoin_integral (aeval_mem_adjoin_singleton k u)

theorem aeval_mem_adjoin_1 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def relative_function_degree (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem integral_mul_inv_pow_mono {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (integral_of_mem_adjoin_integral
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem relative_degree_le_of_integral {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    relative_function_degree k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold relative_function_degree
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem is_integral_mul_inv_pow_relative_degree {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ relative_function_degree k t f) := by
  classical
  have hex := exists_integral_scaling_at_infinity ht hf
  unfold relative_function_degree
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem is_integral_mul_inv_pow_iff_degree_le {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ relative_function_degree k t f ≤ D :=
  ⟨relative_degree_le_of_integral, integral_mul_inv_pow_mono (is_integral_mul_inv_pow_relative_degree ht hf)⟩

theorem eq_zero_of_integral_at_both_ends (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (integral_of_mem_adjoin_integral (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (algebraic_of_integral_both_charts ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have h_loc_9423 : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have height_bound_prod := (integral_of_mem_adjoin_integral
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at height_bound_prod
  exact algebraic_of_integral_both_charts ht
    (integral_of_mem_adjoin_integral (Algebra.self_mem_adjoin_singleton k t)) h_loc_9423

variable {ι : Type} [Fintype ι]

structure IntegralThetaFamily (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  integral_solution_of_inverse_matrices : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem adjoin_smul_eq_mul_1 (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem IntegralThetaFamily.integral_extension_map {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : IntegralThetaFamily k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.integral_solution_of_inverse_matrices _ hy
  have hlo_123 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have definable_irreducible_chart_criterion : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem definable_irreducible_chart_criterion) (aeval_mem_adjoin_1 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [adjoin_smul_eq_mul_1, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem polynomial_coefficients_eq_of_linear_independent {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), aeval_mem_adjoin_1 t _⟩ : k⟮t⟯)) (by
      simp only [adjoin_smul_eq_mul_1, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem IntegralThetaFamily.power_series_condition_reindex {t : K} {ω : ι → K} (hω : IntegralThetaFamily k t ω) (e : ι ≃ ι) :
    IntegralThetaFamily k t (ω ∘ e) where
  integral l := hω.integral (e l)
  integral_solution_of_inverse_matrices f hf := by
    obtain ⟨c, hc⟩ := hω.integral_solution_of_inverse_matrices f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem IntegralThetaFamily.differential_sum_erase [DecidableEq ι] {t : K} {ω : ι → K} (hω : IntegralThetaFamily k t ω)
    (analytic_at_of_local_condition : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    IntegralThetaFamily k t (Function.update ω analytic_at_of_local_condition
      (algebraMap k K a * ω analytic_at_of_local_condition + ∑ l ∈ univ.erase analytic_at_of_local_condition, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l analytic_at_of_local_condition with rfl | hl
    · rw [Function.update_self]
      refine ((integral_of_mem_adjoin_integral (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (integral_of_cleared_coefficients t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  integral_solution_of_inverse_matrices f hf := by
    obtain ⟨c, hc⟩ := hω.integral_solution_of_inverse_matrices f hf
    let c0 : k[X] := C a⁻¹ * c analytic_at_of_local_condition
    refine ⟨Function.update (fun l => c l - c0 * q l) analytic_at_of_local_condition c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ analytic_at_of_local_condition), ← Finset.add_sum_erase _ _ (mem_univ analytic_at_of_local_condition)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase analytic_at_of_local_condition, aeval t (Function.update (fun l => c l - c0 * q l) analytic_at_of_local_condition c0 x) *
        Function.update ω analytic_at_of_local_condition (algebraMap k K a * ω analytic_at_of_local_condition + ∑ l ∈ univ.erase analytic_at_of_local_condition, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase analytic_at_of_local_condition, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c analytic_at_of_local_condition) := by
      change aeval t (C a⁻¹ * c analytic_at_of_local_condition) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω analytic_at_of_local_condition) * hc0

theorem IntegralThetaFamily.finite_polynomial_system_estimate {t : K} {ω : ι → K} (hω : IntegralThetaFamily k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    IntegralThetaFamily k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((integral_of_cleared_coefficients t _).mul (hω.integral j))
  integral_solution_of_inverse_matrices f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.integral_solution_of_inverse_matrices f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem scaled_product_integral_at_infinity {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + relative_function_degree k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + relative_function_degree k t w := ⟨E - relative_function_degree k t w, by omega⟩
  have hle_121 : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + relative_function_degree k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ relative_function_degree k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, aeval_reflect_inv ht hle_121]
  exact (integral_of_cleared_coefficients _ _).mul (is_integral_mul_inv_pow_relative_degree ht hw)

theorem relative_degree_one_1 (t : K) : relative_function_degree k t (1 : K) = 0 :=
  Nat.le_zero.1 (relative_degree_le_of_integral (D := 0) (by simpa using isIntegral_one))

def differential_basis_condition (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  IntegralThetaFamily k t ω ∧ ∀ ω' : ι → K, IntegralThetaFamily k t ω' →
    ∑ l, relative_function_degree k t (ω l) ≤ ∑ l, relative_function_degree k t (ω' l)

theorem exists_theta_family_of_integral {t : K} (h : ∃ ω : ι → K, IntegralThetaFamily k t ω) :
    ∃ ω : ι → K, differential_basis_condition k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, IntegralThetaFamily k t ω ∧ ∑ l, relative_function_degree k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' h_loc_10146 => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', h_loc_10146, rfl⟩

theorem differential_basis_condition.hei_100 {t : K} {ω ω' : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    (h_loc_10146 : IntegralThetaFamily k t ω') (hle : ∀ l, relative_function_degree k t (ω' l) ≤ relative_function_degree k t (ω l)) :
    differential_basis_condition k t ω' :=
  ⟨h_loc_10146, fun h_loc_8995 h'' => (Finset.sum_le_sum fun l _ => hle l).trans (stable_subspace_of_commuting_span.2 h_loc_8995 h'')⟩

end Corollaries_1.Curves_1.IntegralIntermediateField_2
