module

public import P.SumAuxiliaryDigitsEq_M72448
public import P.ExistsBoundedIntegerKernelGenerators_M62638
public import P.EventuallyAndOfFieldExtensions_M37214

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace LogarithmicSum

noncomputable def exists_quartic_decomposition (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem rational_family_bound_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ exists_quartic_decomposition T :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_eval_le_quartic_bound (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ exists_quartic_decomposition T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem quartic_invariant_pow (n : ℕ) (T : (∀ v, Y v) → ℚ) : exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic n T) = exists_quartic_decomposition T ^ n := by
  simp only [exists_quartic_decomposition, exists_uniform_valuation_bound_of_is_algebraic, Rat.cast_prod, abs_prod, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem power_complexity_le_exp (n : ℕ) (T : (∀ v, Y v) → ℚ) : exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic n T) ≤ Real.exp (exists_quartic_decomposition T * n) :=
  (quartic_invariant_pow n T).le.trans (auxiliary_product_pow_le_exp (rational_family_bound_nonneg T) n)

theorem card_pi_fin_eq_pow (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def auxiliary_polynomial_bounds_pow (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem span_power_bound_comp (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T) z = exists_uniform_valuation_bound_of_is_algebraic (l * m) T fun v => auxiliary_polynomial_bounds_pow l m _ (z v) := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [auxiliary_polynomial_bounds_pow]

theorem span_bound_factorization (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v)
      (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, exists_uniform_valuation_bound_of_is_algebraic (l * m + r) S x =
        exists_uniform_valuation_bound_of_is_algebraic r S (fun v => g₀ v (x v)) * exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S) fun v => g₁ v (x v) := by
  refine ⟨fun _ x i => x (Fin.natAdd (l * m) i),
    fun _ x i j => x (Fin.castAdd r (finProdFinEquiv (i, j))), fun x => ?_⟩
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_add]
  refine (mul_comm _ _).trans (congrArg (_ * ·) ?_)
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]

theorem product_family_comparison (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ)
    (z : ∀ v, Fin n → X v × Y v) :
    exists_uniform_valuation_bound_of_is_algebraic n (exists_bounded_integer_kernel_generators S T) z =
      exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, prod_mul_distrib, Equiv.arrowProdEquivProdArrow]

theorem finite_product_power_bound {A : Type} [DecidableEq A] (n : ℕ) :
    exists_uniform_valuation_bound_of_is_algebraic n (finite_product_integrality (A := A) (univ : Finset V)) = finite_product_integrality (A := Fin n → A) univ := by
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, finite_product_integrality, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end LogarithmicSum

open LogarithmicSum

variable {O : GrowthScale} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

theorem finite_assignment_approximation.mono {θ acc acc' : ℝ} {J : ℕ} (h : finite_assignment_approximation θ acc J S T)
    (ha : acc ≤ acc') :
    finite_assignment_approximation θ acc' J S T :=
  h.imp fun _ ⟨e, W, hx⟩ => ⟨e, W, fun x => (hx x).trans ha⟩

theorem tensor_growth_comparison.tensor_growth_of_eventual_estimates (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      weighted_law_comparison θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T)) :
    tensor_growth_comparison O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with complex_coordinates
  have h0 : 0 < η' := by positivity
  obtain ⟨n₀, hn₀, hh⟩ :=
    (GrowthScale.StableLiftFamily.stable_lift_rescale (h η' h0) one_le_two).eve_100 (O.eventual_lower_bound_stable ((9 + 4 / η' ^ 2) / η'))
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨⟨h2C, hA⟩, hl⟩ := hh C hC n hn
  obtain ⟨a, ha, hd⟩ := exists_indep_uniform_split h0 hC (by linarith) hl
  obtain ⟨J, blo_104, hap⟩ := (hA θ).finite_assignment_approximation_step (hT.exists_uniform_valuation_bound_of_is_algebraic n) a
  refine ⟨J, blo_104.trans ?_, hap.mono ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.cast_nonneg ha _)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, complex_coordinates]
    congr 1
    field_simp
    push_cast
    ring
  · simp only [neg_mul]
    linarith [exp_neg_add_exp_neg_le (a := 2 * C * n) (b := C * n) (by nlinarith) le_rfl]

theorem tensor_growth_comparison.tensor_growth_of_integral_1 (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.StableLiftFamily fun C n => ∀ θ : ℝ,
      weighted_law_comparison θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T)) :
    tensor_growth_comparison O S T :=
  tensor_growth_comparison.tensor_growth_of_eventual_estimates hT fun η hη =>
    ((h η hη).eve_100 (GrowthScale.eventual_lower_bound_stable O (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
      (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (linear_le_exp_of_threshold hη hn.2))

theorem tensor_growth_comparison.approx (h : tensor_growth_comparison O S T) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      weighted_law_comparison θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  exact ⟨exists_quartic_decomposition T, rational_family_bound_nonneg T, fun η hη => GrowthScale.StableLiftFamily.mono (h η hη) fun _ _ n hn θ =>
    let ⟨_, blo_104, hA⟩ := hn θ
    (hA.weighted_law_of_approximation (Real.one_le_exp (mul_nonneg (rational_family_bound_nonneg T) n.cast_nonneg))
      (power_complexity_le_exp n T)).mono le_rfl blo_104 le_rfl⟩

end Ari_102
