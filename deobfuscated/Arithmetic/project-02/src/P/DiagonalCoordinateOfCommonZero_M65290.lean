module
public import P.NeighborhoodEqEmptyIff_M78173
public import P.FlatBoundOfSurjectiveTests_M05418

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} {E : AdditiveGroupFunctorLift T t}

namespace AffineChartSections
variable (D : E.AffineChartSections) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k}

def indexed_coordinate_polynomial_6 (c' : Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) →
      MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k) (a : Fin (polynomial_order_bound_1 r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ coordinate_values : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → coordinate_values l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (coordinate_values m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.exists_embedding_tensor_retraction l (fun m => inl (ξ m) + inr (coordinate_values m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.exists_embedding_tensor_retraction l (fun m => inl (ξ m) + inr (coordinate_values m)) U m).snd =
      ∑ m, aeval ξ (P m) * coordinate_values m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem diagonal_coordinate_of_common_zero (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (h_loc_17569 : Homogeneous_1 ρ') (hC : D.CutOutInWeight_1 ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (polynomial_order_bound_1 r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (exists_geometric_bound_of_generators r t b₀ b₀ none) ≠ 0) {c : Fin (polynomial_order_bound_1 r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (exists_geometric_bound_of_generators r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, h_lt_505, hxs⟩ := D.exists_residue_approximation h_loc_17569 hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.exists_embedding_tensor_retraction b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (exists_geometric_bound_of_generators r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show exists_geometric_bound_of_generators r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.chart_coordinate_relation hT u h1 h_lt_505] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem homogeneous_coordinate_system_of_coefficients (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) (h_loc_17569 : Homogeneous_1 ρ') (hC : D.CutOutInWeight_1 ρ') {M : ℕ}
    {c' : Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) → Fin (polynomial_order_bound_1 r t + 1) →
      MvPolynomial (Fin (polynomial_order_bound_1 r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (h_loc_1568 : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (polynomial_order_bound_1 r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (h_loc_13537 : D.indexed_coordinate_polynomial_6 c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (polynomial_order_bound_1 r t + 1) → L} (hxy : w_arith.AmpleCotangent_1.Tangent_1 ρ' x y)
    (hl : x (exists_geometric_bound_of_generators r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (exists_geometric_bound_of_generators r t b l ε) ≠ 0) :
    logValue_1 M (c' a (exists_geometric_bound_of_generators r t l l none)) ∅ (exists_geometric_bound_of_generators r t l l none) x y =
      ∑ m, aeval (fun m => x (exists_geometric_bound_of_generators r t b m ε) / x (exists_geometric_bound_of_generators r t b l ε)) (P m) *
          ((x (exists_geometric_bound_of_generators r t b l ε) * y (exists_geometric_bound_of_generators r t b m ε) - x (exists_geometric_bound_of_generators r t b m ε) * y (exists_geometric_bound_of_generators r t b l ε)) /
            x (exists_geometric_bound_of_generators r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (exists_geometric_bound_of_generators r t l l (some (j, true))) / x (exists_geometric_bound_of_generators r t l l (some (j, true))) -
          y (exists_geometric_bound_of_generators r t l l none) / x (exists_geometric_bound_of_generators r t l l none)) := by
  classical
  obtain ⟨-, h_arg_7007⟩ := hxy
  let Z : Fin (polynomial_order_bound_1 r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have int_109 : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [polynomial_derivation_rank_condition.aeval_dual_numbers, (h_arg_7007 i).1, (h_arg_7007 i).2]
    simp
  let s : DualNumber L := inl (x (exists_geometric_bound_of_generators r t l l none))⁻¹ + inr (-y (exists_geometric_bound_of_generators r t l l none) / x (exists_geometric_bound_of_generators r t l l none) ^ 2)
  let W : Fin (polynomial_order_bound_1 r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (exists_geometric_bound_of_generators r t l l none))⁻¹ * x m) +
      inr ((y m * x (exists_geometric_bound_of_generators r t l l none) - x m * y (exists_geometric_bound_of_generators r t l l none)) / x (exists_geometric_bound_of_generators r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have polynomial_condition_6 : W (exists_geometric_bound_of_generators r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have h_lt_1233 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := h_loc_17569 i
    rw [polynomial_derivation_rank_condition.aeval_smul_of_is_homogeneous hd, int_109, mul_zero]
  obtain ⟨Ξ, U, h_arg_8372, h_arg_11031, h_cont_42⟩ := hC (DualNumber L) l W polynomial_condition_6 h_lt_1233
  have h_loc_23822 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.exists_etale_solution (hT l) h_arg_8372 h_arg_11031
  have h_loc_23711 : ∀ m, W (exists_geometric_bound_of_generators r t b m ε) = Ξ m * W (exists_geometric_bound_of_generators r t b l ε) := fun m => by
    rw [h_cont_42, eval_coordinate_multiplier, eval_coordinate_multiplier, h_arg_8372, one_mul]
    ring
  have h_loc_6421 : ∀ j, W (exists_geometric_bound_of_generators r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [h_cont_42, eval_coordinate_multiplier, h_arg_8372, D.etale_solution_spec l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := h_loc_13537 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [h_arg_8372]) (by simp [h_arg_8372])
    (by rw [← h_loc_23822]; exact h_arg_11031)
  beta_reduce at key
  rw [← h_loc_23822, ← h_cont_42] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← polynomial_derivation_rank_condition.normalized_coordinate_sum (hhom a _) (h_loc_1568 a _) hl]
  refine key.trans ?_
  have finite_family_of_valuation_bound : IsUnit s := (Units.mkOfMulEqOne s (Z (exists_geometric_bound_of_generators r t l l none)) (by simpa [W] using polynomial_condition_6)).isUnit
  have h_exists_100 : ∀ m, Z (exists_geometric_bound_of_generators r t b m ε) = Ξ m * Z (exists_geometric_bound_of_generators r t b l ε) := fun m => finite_family_of_valuation_bound.mul_left_cancel (by
    have h := h_loc_23711 m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (exists_geometric_bound_of_generators r t b m ε) = (Ξ m).fst * x (exists_geometric_bound_of_generators r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (h_exists_100 m)
  have hs : ∀ m, y (exists_geometric_bound_of_generators r t b m ε) = (Ξ m).fst * y (exists_geometric_bound_of_generators r t b l ε) + (Ξ m).snd * x (exists_geometric_bound_of_generators r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_exists_100 m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (exists_geometric_bound_of_generators r t b m ε) / x (exists_geometric_bound_of_generators r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (exists_geometric_bound_of_generators r t b l ε) * y (exists_geometric_bound_of_generators r t b m ε) - x (exists_geometric_bound_of_generators r t b m ε) * y (exists_geometric_bound_of_generators r t b l ε)) / x (exists_geometric_bound_of_generators r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (exists_geometric_bound_of_generators r t b l ε)) * hs m + y (exists_geometric_bound_of_generators r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (exists_geometric_bound_of_generators r t l l (some (j, true))) / x (exists_geometric_bound_of_generators r t l l (some (j, true))) - y (exists_geometric_bound_of_generators r t l l none) / x (exists_geometric_bound_of_generators r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← h_loc_6421 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (exists_geometric_bound_of_generators r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (exists_geometric_bound_of_generators r t l l none) / x (exists_geometric_bound_of_generators r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← h_loc_6421 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (exists_geometric_bound_of_generators r t b m ε) / x (exists_geometric_bound_of_generators r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end AffineChartSections
end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
