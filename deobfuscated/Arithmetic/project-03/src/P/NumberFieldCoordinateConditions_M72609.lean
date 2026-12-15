module
public import P.LocalProfilesLeOne_M39036
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p]

structure BivariatePolynomialData (M : LocalReductionData p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (prime_poly_ring p k)[X][Y]
  Q : α → (prime_poly_ring p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  standard_monomial_mem_2 : s ∈ Submodule.span (prime_poly_ring p k) (Set.range E)
  normalized_mem_span : x * s ∈ Submodule.span (prime_poly_ring p k) (Set.range E)
  prime_polynomial_ne_zero_eq : M.red s ≠ 0
  filtered_section_mul_derivative : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  adjoin_eq_top_of_consecutive_orders : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  valuation_growth_of_transcendental : valuation_tuple_condition k (M.red x)

namespace BivariatePolynomialData
variable {M : LocalReductionData p k K A} {E : α → A} (c : BivariatePolynomialData M E) {P : PadicComplexValuation k K}

def Num_100 (P : PadicComplexValuation k K) : Prop := iterated_derivative_bound (M.red c.x) (M.red c.y) (polynomial_condition_of_prime_lift c.G) P

omit [CharP K p] in
theorem valuation_bound_of_cusp_coeffs : aevalAeval (M.red c.x) (M.red c.y) (polynomial_condition_of_prime_lift c.G) = 0 := by
  rw [← M.red_aeval_aeval, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem aeval_aeval_mem {S : Subring A} (hl : ∀ l, algebraMap (prime_poly_ring p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (prime_poly_ring p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem Num_100.reduced_value_le_one (h : c.Num_100 P) : P.1 (M.red c.y) ≤ 1 :=
  valuation_le_one_of_monic P (monic_prime_lift c.monic) c.valuation_bound_of_cusp_coeffs h.1

omit [CharP K p] in
theorem Num_100.exists_weighted_monomial_same_reduction (h : c.Num_100 P) :
    ∃ b, M.weighted_monomial_condition_1 E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.filtered_section_mul_derivative a)
    simp only [map_mul, map_pow, M.red_aeval_aeval, prime_lift_derivative] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (bivariate_evaluation_valuation_le_one P h.1 h.reduced_value_le_one _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.prime_polynomial_ne_zero_eq
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra szp_100
    simp only [not_exists, not_le] at szp_100
    have key : ∀ u ∈ Submodule.span (prime_poly_ring p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact szp_100 a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.residue_expansion_of_constant]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)) hu
    exact lt_irrefl _ (key _ c.standard_monomial_mem_2)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem Num_100.valuation_profile_le_one (h : c.Num_100 P) {φ : M.Lift} (hφ : P.1 (φ.compare_local_measure_profiles c.x) ≤ 1) : P.1 (φ.compare_local_measure_profiles c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ prime_polynomial_subring p P.1.integer :=
    mem_prime_subring_iff.2 ⟨by rw [φ.reduce_hom]; exact h.1, hφ⟩
  have hF : ∀ i j, ((map_bivariate_prime_poly (algebraMap k K) c.G).coeff i).coeff j ∈ prime_polynomial_subring p P.1.integer := by
    intro i j
    simp only [map_bivariate_prime_poly, coeff_map, coe_mapRingHom]
    exact map_mem_prime_polynomial_subring (fun a => valuation_algebra_map_le_one_3 P a) _
  have hQ : ∀ i, ((map_bivariate_prime_poly (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      prime_polynomial_subring p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have exi_115 : ∀ H : (prime_poly_ring p k)[X][Y], ((map_bivariate_prime_poly (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.witt_hom_aeval_aeval]
  have h0 : ((map_bivariate_prime_poly (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [exi_115, c.aeval_eq_zero, map_zero]
  have hy0 : prime_polynomial_eval (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.reduce_hom]; exact h.reduced_value_le_one
  have hd : prime_polynomial_eval ((derivative ((map_bivariate_prime_poly (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G)) := by
    rw [derivative_map, ← map_bivariate_derivative, exi_115, φ.reduce_hom, M.red_aeval_aeval, prime_lift_derivative]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G))) = 1 := h.2
  have eva_108 : aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := mem_prime_subring_of_simple_root hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ eva_108)
  exact (mem_prime_subring_iff.1 hmem).2

omit [CharP K p] in
private theorem Num_100.lift_aeval_aeval_mem_integer (h : c.Num_100 P) {φ : M.Lift} (hφ : P.1 (φ.compare_local_measure_profiles c.x) ≤ 1)
    (hy : P.1 (φ.compare_local_measure_profiles c.y) ≤ 1) (Q : (prime_poly_ring p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ prime_polynomial_subring p P.1.integer :=
  aeval_aeval_mem (S := (prime_polynomial_subring p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.hom_algebra_map]
      exact map_mem_prime_polynomial_subring (fun a => valuation_algebra_map_le_one_3 P a) l)
    (mem_prime_subring_iff.2 ⟨by rw [φ.reduce_hom]; exact h.1, hφ⟩)
    (mem_prime_subring_iff.2 ⟨by rw [φ.reduce_hom]; exact h.reduced_value_le_one, hy⟩) Q

theorem Num_100.plane_parametrization_of_vanishing (h : c.Num_100 P) {φ : M.Lift} (hφ : P.1 (φ.compare_local_measure_profiles c.x) ≤ 1) : M.plane_parametrization_condition E P φ := by
  have hm := h.lift_aeval_aeval_mem_integer hφ (h.valuation_profile_le_one hφ)
  have finite_family_of_valuation_bound : IsUnit c.s := M.is_unit_of_red_ne_zero _ c.prime_polynomial_ne_zero_eq
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.red_aeval_aeval, prime_lift_derivative]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.is_unit_of_red_ne_zero _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ prime_polynomial_subring p P.1.integer := by
    refine inv_mem_prime_subring_of_eval (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.reduce_hom, M.reduction_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ prime_polynomial_subring p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have spe_100 := Ring.mul_inverse_cancel _ finite_family_of_valuation_bound
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.filtered_section_mul_derivative a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * spe_100
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.exists_weighted_monomial_same_reduction
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.prime_polynomial_ne_zero_eq
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.reduction_ring_inverse, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.is_unit_of_red_ne_zero _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ prime_polynomial_subring p P.1.integer := by
    refine inv_mem_prime_subring_of_eval (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.reduce_hom, M.reduction_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.is_unit_of_red_ne_zero _ hb.1
  refine LocalReductionData.plane_parametrization_of_ratio_bound hb fun a => ?_
  have weighted_idempotent_presentation := Ring.mul_inverse_cancel _ hwu
  have antilinear_part_eq := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * weighted_idempotent_presentation +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * antilinear_part_eq
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (mem_prime_subring_iff.1 hmem).2

theorem Num_100.coordinate_mem_linear_filtration (h : c.Num_100 P) : c.x ∈ M.valuation_subalgebra E P := by
  obtain ⟨b, hb, hbs⟩ := h.exists_weighted_monomial_same_reduction
  have wed_100 : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.reduction_ring_inverse, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.prime_polynomial_ne_zero_eq)]
  exact LocalReductionData.mem_valuation_subalgebra_of_mul_unit (LocalReductionData.span_ratio_mem_valuation_subalgebra hb c.standard_monomial_mem_2) wed_100
    (LocalReductionData.span_ratio_mem_valuation_subalgebra hb c.normalized_mem_span) (mul_assoc _ _ _).symm

theorem Num_100.snd_mem_ring (h : c.Num_100 P) : c.y ∈ M.valuation_subalgebra E P :=
  LocalReductionData.local_profiles_le_one.2 fun φ hφ =>
    ⟨h.reduced_value_le_one, h.valuation_profile_le_one (LocalReductionData.local_profiles_le_one.1 h.coordinate_mem_linear_filtration φ hφ).2⟩

theorem Num_100.binary_eval_mem_valuation_ring (h : c.Num_100 P) (Q : (prime_poly_ring p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.valuation_subalgebra E P :=
  aeval_aeval_mem (S := (M.valuation_subalgebra E P).toSubring) (fun l => (M.valuation_subalgebra E P).algebraMap_mem l)
    h.coordinate_mem_linear_filtration h.snd_mem_ring Q

end BivariatePolynomialData
end w_arith.scalar_extension_condition_1
