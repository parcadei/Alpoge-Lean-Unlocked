module
public import P.ScalarValuesPowEqOfEq_M73127
public import P.ProdMulMemPowerSpan_M20434

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (k) in
def local_value_condition_1 (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : PadicComplexValuation k F → F) : Prop :=
  α ∈ valuation_algebra_map k F ∧ ∀ c, valuation_scalar_value k x (f c • α) = δ c

theorem exists_bounded_quotient_remainder {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have orbit_height := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have height_ratio_le := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : valuation_tuple_condition k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : PadicComplexValuation k F → F}
include hx

theorem local_value_condition_1.valuation_scalar_eq_on_power_span {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : power_span_1 k x n ≤ Submodule.span k (Set.range f)) (hα : local_value_condition_1 k x f δ α)
    (hβ : local_value_condition_1 k x f δ β) {h : F} (hh : h ∈ power_span_1 k x M) :
    valuation_scalar_value k x (h • α ^ p) = valuation_scalar_value k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := exists_valuation_linear_form hx hα.1
  obtain ⟨ψ, hψ⟩ := exists_valuation_linear_form hx hβ.1
  refine scalar_values_pow_eq_of_eq hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem local_value_condition_1.power_span_decomposition_bound (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : power_span_1 k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : power_span_1 k x j ≤ Submodule.span k (Set.range η)) (hα : local_value_condition_1 k x f δ α) {b : ι}
    (hb : f b ∈ power_span_1 k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), valuation_scalar_value k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := exists_valuation_linear_form hx (pow_mem_valuation_algebra hα.1 p)
  have house_zero_2 : ∀ g ∈ power_span_1 k x (n * m + j), valuation_scalar_value k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (power_span_le_span_products hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact scalar_values_vanish_of_pow hx hM hg hn hα.1 house_zero_2 (f b) hb

end w_arith.scalar_extension_condition_1
