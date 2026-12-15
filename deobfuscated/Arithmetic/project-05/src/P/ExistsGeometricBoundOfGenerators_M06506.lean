module
public import P.CutOutInWeight_M81117
public import P.AevalSmulOfIsHomogeneous_M11592

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift

def exists_geometric_bound_of_generators (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (polynomial_order_bound_1 r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem index_encode (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (exists_geometric_bound_of_generators r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem generator_indices_eq {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : exists_geometric_bound_of_generators r t b l ε = exists_geometric_bound_of_generators r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [index_encode, Prod.mk.injEq] at h'
  exact h'

variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

namespace AffineChartSections
variable (D : E.AffineChartSections)

@[simp] theorem eval_coordinate_multiplier (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.exists_embedding_tensor_retraction b x u (exists_geometric_bound_of_generators r t b'' l ε) = x l * aeval x (D.H b b'' ε) * unit_or_inverse u ε := by
  simp [exists_embedding_tensor_retraction]

theorem aeval_denominator_ne_zero_1 (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.exists_etale_solution (hT b₀) h1 h0
  have hQ' : T.EtaleSolution Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.etale_solution_reindex_iff hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.etale_solution_reindex_iff hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.proj_sec_etale_solution b₀ L _) hQ, T.ext (D.proj_sec_etale_solution b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.aeval_chart_transition b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.etale_solution_spec b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (is_unit_unit_or_inverse _ ε).ne_zero

theorem chart_coordinate_relation (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.exists_embedding_tensor_retraction b₀ ξ u (exists_geometric_bound_of_generators r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [eval_coordinate_multiplier]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.exists_etale_solution (hT b₀) h1 h0
    rw [D.etale_solution_zero_coord b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.aeval_denominator_ne_zero_1 hT h1 h0 hb ε)) (is_unit_unit_or_inverse _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k}

theorem exists_residue_approximation (h_loc_17569 : Homogeneous_1 ρ') (hC : D.CutOutInWeight_1 ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (polynomial_order_bound_1 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (exists_geometric_bound_of_generators r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (exists_geometric_bound_of_generators r t b₀ b₀ none))⁻¹ • x = D.exists_embedding_tensor_retraction b₀ ξ u := by
  refine hC L b₀ _ (show (x (exists_geometric_bound_of_generators r t b₀ b₀ none))⁻¹ * x (exists_geometric_bound_of_generators r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := h_loc_17569 i
  rw [polynomial_derivation_rank_condition.aeval_smul_of_is_homogeneous hd, hx i, mul_zero]

end AffineChartSections
end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
