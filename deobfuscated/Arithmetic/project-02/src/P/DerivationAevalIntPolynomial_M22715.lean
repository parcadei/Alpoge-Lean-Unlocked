module
public import P.EvaluateIndexedCoordinates_M62515
public import P.ResidueCongrMul_M43385
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma derivation_aeval_int_polynomial {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    derivation_mv_polynomial_aeval (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem effective_coset_polynomial_bound_2 {G : ℕ → ℕ} (hG : Num_100 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousMatrixFamily ρ) (hlo_122 : effective_coset_condition_1 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : marked_index_space r B ≃ σ ⊕ ν) (τ : Fin intermediate_field_matrix_condition_8.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ intermediate_field_matrix_condition_8.m ∧ (∀ i, Bounded_1 intermediate_field_matrix_condition_8.m (ρ' i)) ∧ Tangent_1 ρ' x' v' ∧
      (∀ i, x' (eq i) = marked_coordinates θ qs e z o i) ∧ ¬ Exceptional_1 (growth_index G intermediate_field_matrix_condition_8.m) (x' ∘ Sum.inl) ∧
      ∀ φ : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F, (∀ i, intermediate_field_matrix_condition_8.w i ∈ φ.A ∧ φ.val (intermediate_field_matrix_condition_8.w i) = marked_coordinates θ qs e z o i) →
        (∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ φ.A) → ∀ I : Fin intermediate_field_matrix_condition_8.Z.n → marked_index_space r B,
          evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I = coordinate_minor x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : marked_index_space r B → F := marked_coordinates θ qs e z o
  let σ := {c // c ∈ intermediate_field_matrix_condition_8.T}
  let ν := {c // c ∉ intermediate_field_matrix_condition_8.T}
  let eq : marked_index_space r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ intermediate_field_matrix_condition_8.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (intermediate_field_matrix_condition_8.coordinate_polynomials_1 i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have h_loc_12108 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (intermediate_field_matrix_condition_8.coordinate_polynomials_1 i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, h_loc_12108]
  have house_zero_2 : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, h_loc_12108]
    exact intermediate_field_matrix_condition_8.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := intermediate_field_matrix_condition_8.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have dif_105 : M.det ≠ 0 := by
    intro h
    obtain ⟨v, height_cons_one_le_sum, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine height_cons_one_le_sum (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun h_loc_24619 i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : Tangent_1 ρ' x' v' := by
    refine ⟨house_zero_2, dif_105, fun s t => rfl, fun s i => ?_⟩
    have h_loc_8005 : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ dif_105]
    have hme_100 := congrFun h_loc_8005 i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hme_100
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hme_100]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    intermediate_field_matrix_condition_8.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (card_marked_index_le hG hlo_122.succ_rank_le_genus).trans (hm₀.trans intermediate_field_matrix_condition_8.index_and_power_bounds)
  · exact fun i => (intermediate_field_matrix_condition_8.bounded i.1 i.2).rename _
  · exact intermediate_field_matrix_condition_8.not_exceptional
  intro φ hφ hD I
  have h_loc_8306 : ζ = fun c => φ.val (intermediate_field_matrix_condition_8.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (eq.symm l)))) = v' (intermediate_field_matrix_condition_8.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := intermediate_field_matrix_condition_8.dual j (intermediate_field_matrix_condition_8.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w t.1)) - (if intermediate_field_matrix_condition_8.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = intermediate_field_matrix_condition_8.free.symm t
      · subst hj
        simp [φ.val_100]
      · have hj' : intermediate_field_matrix_condition_8.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.place_val_zero]
    · have hw : ∀ c, intermediate_field_matrix_condition_8.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval intermediate_field_matrix_condition_8.w (pderiv c (intermediate_field_matrix_condition_8.coordinate_polynomials_1 i.1)) ∈ φ.A := fun c =>
        (pointed_polynomial_specialization_condition.place_aeval φ intermediate_field_matrix_condition_8.w hw _).1
      have h_loc_5629 : ∀ c, φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w c)) *
          aeval (fun c => φ.val (intermediate_field_matrix_condition_8.w c)) (pderiv c (intermediate_field_matrix_condition_8.coordinate_polynomials_1 i.1)) =
          φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w c) * aeval intermediate_field_matrix_condition_8.w (pderiv c (intermediate_field_matrix_condition_8.coordinate_polynomials_1 i.1))) := fun c => by
        rw [φ.residue_congr_mul (hD j c) (hmem c), (pointed_polynomial_specialization_condition.place_aeval φ intermediate_field_matrix_condition_8.w hw _).2]
      have hfst : ∑ l, φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, h_loc_8306, h_loc_5629]
        rw [← (pointed_polynomial_specialization_condition.place_val_linear_combination φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← derivation_aeval_int_polynomial, intermediate_field_matrix_condition_8.rel i.1 i.2, map_zero, φ.place_val_zero]
      rw [← htan.2.2.2 (intermediate_field_matrix_condition_8.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (intermediate_field_matrix_condition_8.free j) i,
        sub_self]
  rw [evaluate_indexed_coordinates, coordinate_minor, ← Matrix.det_submatrix_equiv_self intermediate_field_matrix_condition_8.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have wed_100 := congrFun (hy (intermediate_field_matrix_condition_8.free.symm s)) (eq (I (intermediate_field_matrix_condition_8.free.symm t)))
  rw [Equiv.apply_symm_apply] at wed_100
  rw [← wed_100, hx', h_loc_8306, Equiv.symm_apply_apply]

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
