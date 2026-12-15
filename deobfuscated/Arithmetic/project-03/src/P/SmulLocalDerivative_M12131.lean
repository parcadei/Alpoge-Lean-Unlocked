module
public import P.ExistsPrescribedValuationValues_M35342
public import P.SimpleExtensionValuationAtConstant_M41523
public import P.ValuationAevalLePowTotalDegree_M74314

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

open Classical in
def local_derivative (t f : F) : PadicComplexValuation k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem local_derivative_mem_valuation_algebra (t f : F) : (local_derivative t f : PadicComplexValuation k F → F) ∈ valuation_algebra_map k F := by
  refine mem_valuation_algebra_of_finite_exceptions ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [local_derivative])
  · exact (finite_valuation_ne_one (k := k) ht).subset fun P hP h1 => hP (by simp [local_derivative, h1])

omit [IsAlgClosed k] [Mie_100 k F] in
theorem smul_local_derivative (h t f : F) : h • (local_derivative t f : PadicComplexValuation k F → F) = local_derivative t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [local_derivative, hP]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem local_derivative_pow (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (local_derivative t f : PadicComplexValuation k F → F) ^ n = local_derivative t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [local_derivative, hP, hn]

theorem local_derivative_value_eq_neg_remainder_coeff {t : F} (ht : valuation_tuple_condition k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    valuation_scalar_value k t (local_derivative t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : Mie_100 k k⟮t⟯ := lie_word_functional_of_finite_extension ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := exists_generator_ratio_family top
  have pole : ∀ b : PadicComplexValuation k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← PadicComplexValuation.valuation_exponent_nonneg, e1]; omega
    | some a =>
      have eva_108 : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : Isr_100 k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [local_order_eq_valuation_exponent] at h0
      simp only [eva_108, iff_false, not_not]
      rw [← PadicComplexValuation.valuation_exponent_nonneg, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have over_object : ∀ Q : PadicComplexValuation k F, (adjoin_differential_lie_comparison t).exists_residue_specialization Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (over_residue_specialization (adjoin_differential_lie_comparison t) Q ξ)]
    rfl
  have hsum := adjoin_element_property ht f (e none)
  rw [hf, residue_eq_neg_remainder_coeff (valuation_condition_gen ht) e1 N hB] at hsum
  rw [← hsum, valuation_scalar_value]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, local_derivative]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (adjoin_differential_lie_comparison t).exists_residue_specialization Q = e none := fun e => (over_object Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using residue_map_mul_constant ht Q 0 0
  · simp only [h, (over_object Q).2 h, ↓reduceIte]

theorem local_derivative_value_eq_neg_coeff {x t : F} (hx : valuation_tuple_condition k x) (ht : valuation_tuple_condition k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    valuation_scalar_value k x (local_derivative t (f * (t ^ (n + 1))⁻¹ * rat_func_derivation k x t)) = -Q.coeff n := by
  have e1 : (local_derivative t (f * (t ^ (n + 1))⁻¹ * rat_func_derivation k x t) : PadicComplexValuation k F → F) =
      rat_func_derivation k x t • (local_derivative t (f * (t ^ (n + 1))⁻¹) : PadicComplexValuation k F → F) := by
    rw [smul_local_derivative, mul_comm (rat_func_derivation k x t)]
  rw [e1, ← valuation_scalar_change_parameter hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [local_derivative_value_eq_neg_remainder_coeff ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end w_arith.scalar_extension_condition_1
