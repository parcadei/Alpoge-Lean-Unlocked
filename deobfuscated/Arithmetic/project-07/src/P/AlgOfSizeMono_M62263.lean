module
public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open MvPolynomial
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

namespace MvPolynomialEvaluation_2

theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, eva_108, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, exi_115⟩ := h
  exact ⟨H, eva_108, ⟨exists_weighted_homogeneous_monic_relation.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, exi_115⟩

theorem lem_100 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem double_growth_le_five_iterates {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := lem_100 hG b
    have h' := lem_100 hG (G b)
    have h'' := lem_100 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def polynomial_direction_vector {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem tangent_of_jacobian_det_ne_zero {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (dif_105 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    Tangent_1 ρ x (polynomial_direction_vector ρ x) := by
  refine ⟨h0, dif_105, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 dif_105)
  have h_loc_24619 : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun h_loc_24619 i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [polynomial_direction_vector, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end MvPolynomialEvaluation_2

open MvPolynomialEvaluation_2 in
theorem polynomial_operator_theorem : exists_tangent_with_bounded_minors := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 dif_105
  let E : FinitelyIndexedField := { K := X.K, τ := S.U ⊕ S.T, y := S.exists_embedding_transcendental_image c' (x' ∘ .inl), indep := hS.indep }
  have wed_100 := tangent_of_jacobian_det_ne_zero ρ x' h0 dif_105
  obtain ⟨-, hq, blo_104⟩ := hT g σ ν X.K ρ x' _ hcard hρ wed_100
  have hx : ∀ l, Alg_102 (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : Quo_100 (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨polynomial_direction_vector ρ x', wed_100, fun s l => ?_, fun I => ?_⟩
  · exact alg_111 (hR _ (hq s l)) (double_growth_le_five_iterates hG g)
  · exact alg_111 (hR _ (blo_104 I)) (double_growth_le_five_iterates hG g)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
