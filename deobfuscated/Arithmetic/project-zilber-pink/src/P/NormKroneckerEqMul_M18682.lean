import P.SquareCornerBounds_M28939

set_option autoImplicit false

namespace differentiable_function_integral_estimate.Ari_100
open PolynomialMatrix_4

variable {k k' g g' M M' : ℕ}

theorem exi_138 (g : ℕ) : ContainsSpecialLinear_1 (g + 65536) := Nat.le_add_left _ _

theorem hei_100 (h : Ari_100 k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : Ari_100 k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : Ari_100 k g M) (hk : k' ≤ k) (hg : g' ≤ g) : Ari_100 k' g' M :=
  h.hei_100 ((bound_mono_right k' (Nat.add_le_add_right hg _)).trans (exp_bound_mono hk _))

theorem galois_prime_set_estimate (h : Ari_100 k g M) (h0 : 0 < M') (d : M ∣ M') : Ari_100 k g M' := ⟨h0, h.2.trans d⟩

theorem dvd_of_eval_norm_le (h : Ari_100 k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : Ari_100 k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem indexed_integral_expression (h : Ari_100 k g M) : ContainsSpecialLinear_1 M := ((exi_138 g).E k).mono h.le

theorem standard_growth_le (h : Ari_100 k g M) : g ≤ M := (exists_alg_hom_of_relations k (Nat.le_add_right _ _)).trans h.le

theorem con_101 (h : Ari_100 (k + 1) g M) (l : Le 98 (g + 65536) g') : Ari_100 k g' M :=
  h.hei_100 (exp_iterate_add k 1 _ ▸ bound_mono_right k (valuation_comparison_of_relations (exi_138 g) (Le.add l Le.exists_exponential_counting_parameters)))

theorem exists_auxiliary_constant (h : Ari_100 (k + 1) g M) : Ari_100 k (g + g) M :=
  h.con_101 (Le.add (Le.measure_singleton_eq_zero (Nat.le_add_right _ _)) (Le.measure_singleton_eq_zero (Nat.le_add_right _ _)))

theorem resolution_step_of_smooth (h : Ari_100 (k + 1) g M) : Ari_100 k (g + 1) M := h.con_101 (Le.add (Le.measure_singleton_eq_zero (Nat.le_add_right _ _)) Le.exists_exponential_counting_parameters)

theorem norm_kronecker_eq_mul {P : ℕ → Prop} (h : ∀ M, Ari_100 k g M → P M) : SiegelGeometry.ThresholdIndexedPath P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end differentiable_function_integral_estimate.Ari_100
