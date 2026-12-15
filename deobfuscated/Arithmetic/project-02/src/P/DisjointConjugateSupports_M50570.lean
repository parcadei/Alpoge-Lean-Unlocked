module
public import P.DegreeBoundOfFiberwiseLifting_M30805
public import P.CountingScaleBounds_M75558

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, Mie_100 (k o) (K o)] {σ : ValuativeRankOneBounds}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.FilteredRationalSection → B[X][Y]}

namespace PolynomialDegreeParameters

abbrev polynomial_degree_index (β : PolynomialDegreeParameters σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.eight_times_genus_sub_one * β.d)

def exceptional_coordinate_triple (β : PolynomialDegreeParameters σ) : β.polynomial_degree_index → σ.FilteredRationalSection
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.fifth_inclusion i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.exceptional_index_injection i e] j

structure DisjointConjugateSupports (β : PolynomialDegreeParameters σ) : Prop where
  injective : Function.Injective β.exceptional_coordinate_triple
  ne : ∀ c j l, β.exceptional_coordinate_triple l ≠ σ.s c j

theorem exists_local_uniform_crt (β : PolynomialDegreeParameters σ) (hβ : β.CountingScaleBounds) (h_arg_3587 : β.DisjointConjugateSupports) (h : σ.filtered_section_condition ev ξ υ G N)
    (hB : FiberwiseLinearLifting ev) (hN : ∀ s, bivariate_total_degree_le_1 (σ.wt s * σ.eight_times_genus_sub_one ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : fiber_polynomial_condition_1 ev ξ π a) :
    ∃ (x : σ.ChartCoefficientIndex → B) (y : β.RootVariable → B), ValuativeRankOneBounds.Core x ∧ PolynomialIdentityWitness y x ∧ ValuativeRankOneBounds.exists_local_hypersurface_presentation x = G ∧
      (∀ s, s ∉ Set.range β.exceptional_coordinate_triple → ValuativeRankOneBounds.section_polynomial x s = N s) ∧ finite_family_polynomial y = π ∧ fin_indexed_coefficient y = a ∧
      σ.filtered_section_condition ev ξ υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) (ValuativeRankOneBounds.section_polynomial x) := by
  classical
  obtain ⟨u, hu, h_arg_2547⟩ := h.derivative_power_expansion hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, h_le_8739, hfac, h_loc_9115⟩ := β.exists_auxiliary_bivariate_polynomial hβ h hB hπ hd ha
  let val : β.polynomial_degree_index → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have com_102 : ∀ l, σ.bivariate_weight_condition ev ξ υ G (σ.wt (β.exceptional_coordinate_triple l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [exceptional_coordinate_triple, σ.weight_infinity j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.exceptional_coordinate_triple val N with hN'
  have h_loc_22220 : ∀ l, N' (β.exceptional_coordinate_triple l) = val l := fun l => h_arg_3587.injective.extend_apply _ _ l
  have h_loc_2872 : ∀ s, s ∉ Set.range β.exceptional_coordinate_triple → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have h_mem_1729 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    h_loc_2872 _ fun ⟨l, hl⟩ => h_arg_3587.ne c j l hl
  have h_loc_18644 : σ.filtered_section_condition ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [h_mem_1729]) fun s => ?_
    by_cases hs : s ∈ Set.range β.exceptional_coordinate_triple
    · obtain ⟨l, rfl⟩ := hs
      simp only [ValuativeRankOneBounds.section_value, h_loc_22220]
      exact (com_102 l).2 o
    · simp only [ValuativeRankOneBounds.section_value, h_loc_2872 s hs]
      exact (h o).mem s
  have exists_weighted_homogeneous_monic_relation : ∀ s, bivariate_total_degree_le_1 (σ.wt s * σ.eight_times_genus_sub_one ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.exceptional_coordinate_triple
    · obtain ⟨l, rfl⟩ := hs
      rw [h_loc_22220]
      exact (com_102 l).1
    · rw [h_loc_2872 s hs]
      exact hN s
  have h_loc_13216 : ∀ j, N' (σ.inf j) = u j := fun j => h_loc_22220 (.inl j)
  have hinf : σ.finite_polynomial_family_condition G N' := by
    simp only [ValuativeRankOneBounds.finite_polynomial_family_condition, h_mem_1729, h_loc_13216]
    exact h_arg_2547
  obtain ⟨x, hx, h_loc_22605, h_loc_6434⟩ := h_loc_18644.degree_bound_of_fiberwise_lifting hB exists_weighted_homogeneous_monic_relation hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.exists_right_inverse_of_independent_rows fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.RootVariable → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have exists_mvpolynomial_of_bivariate : finite_family_polynomial y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have h_loc_302 : fin_indexed_coefficient y = a := rfl
  have h_loc_24540 : N' β.eta = η := h_loc_22220 (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => h_loc_22220 (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => h_loc_22220 (.inr (.inr (.inr (1, i, e))))
  have h_loc_12969 : ∀ i e, N' (β.exceptional_index_injection i e) = E i e := fun i e => h_loc_22220 (.inr (.inr (.inr (2, i, e))))
  have h_loc_19188 : ∀ i, N' (β.fifth_inclusion i) = A i := fun i => h_loc_22220 (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, h_loc_22605, fun s hs => ?_, exists_mvpolynomial_of_bivariate, h_loc_302, ?_⟩
  · change β.SectionDivisibilityRelations (ValuativeRankOneBounds.exists_local_hypersurface_presentation x σ.subfield_degree_condition_holds_1) (ValuativeRankOneBounds.section_polynomial x) (finite_family_polynomial y) (fin_indexed_coefficient y)
    rw [h_loc_22605, h_loc_6434, exists_mvpolynomial_of_bivariate, h_loc_302]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [h_mem_1729, h_loc_24540]
      exact h_le_8739
    · rw [htop, hbot, h_loc_24540]
      exact hfac i e
    · simp only [h_mem_1729, h_loc_19188, h_loc_12969, htop, hbot]
      exact h_loc_9115 i
  · rw [h_loc_6434]
    exact h_loc_2872 s hs
  · rw [h_loc_22605, h_loc_6434]
    exact h_loc_18644

end PolynomialDegreeParameters

end w_arith.scalar_extension_condition_1
