module
public import P.SpecializationComparison_M44924
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

theorem aeval_int_mem_intermediate_field {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem independent_family_field_bound {G : ℕ → ℕ} (hG : Pol_100.EquivariantRadialContraction G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ Alg_102 g y (D (y i))) {x : K} (hx : x ∈ L) (hs : Alg_102 g y x) :
    D x ∈ L ∧ Alg_102 (G g) y (D x) := by
  let B : FinitelyIndexedField := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : Pol_100.integral_extension_condition_1 G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : Pol_100.Isn_100 G) B g x hs
  have h_le_1649 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := IntegralExtensions_2.derivation_aeval_eq_sum (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have eva_108 : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have hne_103 : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff eva_108]
    linear_combination -hchain
  rw [hne_103]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (aeval_int_mem_intermediate_field L _ h_le_1649 _) (hD i).1))
    (aeval_int_mem_intermediate_field L _ h_le_1649 _)

end Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
