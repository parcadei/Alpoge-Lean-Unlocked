module
public import P.ExistsJumpBound_M07362
public import P.WeightFiltrationComparison_M85636

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

abbrev arithmetic_index_space (r R : ℕ) : Type :=
  Bool × Set (admissible_support_index (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev weighted_basis_index (s : WeightedBasisData) (R : ℕ) : Type :=
  Fin (two_mul_sub_one_mul_pred s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (arithmetic_index_space s.β.r R)

variable {s : WeightedBasisData} {R : ℕ}

def weighted_basis_index.IsMeromorphicUnitAtCusp (τ : weighted_basis_index s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, FramePoleData.SublatticeShiftAndTailConditions f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def weighted_basis_index.affine_chart_of_stalk_condition (τ : weighted_basis_index s R) (A : ℕ) (root : Fin s.β.r) (h : τ.IsMeromorphicUnitAtCusp root) : PivotPairData s τ.2.1 τ.2.2 where
  lines f := LocalPolynomialData.support_index_locus f.1.2.1
  ε f := if f.1.1 then 1 else 0
  epsilon_le_one_div_hundred f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.weighted_basis_size
  power_pos := by
    have := s.σ.eight_le_genus_bound
    unfold WeightedBasisData.weighted_basis_size
    positivity
  index_sets f := f.1.2.1
  root := root
  inertia_action_of_finite_order f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  right_mem_lines f v wed_100 := ⟨v, wed_100, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem LocalPolynomialData.LocalSeparationBounds.perfect_field_injective_family (hT : FramePoleHypotheses) {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
    {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {lam : chart_finite_index s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.LocalSeparationBounds lam B R A U q) {a : Fin (two_mul_sub_one_mul_pred s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : weighted_basis_index s R) (hτ : τ.IsMeromorphicUnitAtCusp root), Nonempty (C.PlaceAssignment (τ.affine_chart_of_stalk_condition A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      absolute_value_exponent_condition (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have h_loc_10578 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two_le_scale_1; omega)
    exact exists_bounded_difference_exponents hT _ h_loc_10578 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      absolute_value_exponent_condition v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.two_le_scale_1
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have h_loc_10578 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.two_le_scale_1; omega))
    refine exists_bounded_difference_exponents hT _ h_loc_10578 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.fil_101 v i j hij
  choose matrix_coordinate_polynomial_of_nondegenerate exists_extension_matrix_data hmf using hfin
  choose m768693 integral_matrix_hypotheses_of_growth hmi using hinf
  let h_mem_1059 : ∀ l, l ∈ X.S → arithmetic_index_space s.β.r R := fun l hl => (false, C.prime_support_indices l, matrix_coordinate_polynomial_of_nondegenerate l hl, exists_extension_matrix_data l hl)
  let h_loc_20048 : InfinitePlace X.F → arithmetic_index_space s.β.r R := fun v => (true, C.infinite_place_support v, m768693 v, integral_matrix_hypotheses_of_growth v)
  let τ : weighted_basis_index s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, h_mem_1059 l hl = f) ∨ ∃ v, h_loc_20048 v = f})
  have hτ : τ.IsMeromorphicUnitAtCusp root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.finite_place_frame_bound_1 hT l root, fun q hq => hq.1⟩
    · exact ⟨C.infinite_place_frame_bound hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    index_map_eq_1 := fun l => if hl : l ∈ X.S then .inr ⟨h_mem_1059 l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    place_witness_eq := fun v => ⟨h_loc_20048 v, Or.inr ⟨v, rfl⟩⟩
    two_le_scale_1 := h.two_le_scale_1
    two_le_prime_pow_succ := h.two_le_prime_pow_succ
    pow_le := h.pow_le
    bounded_basis_of_large_gap := h.bounded_basis_of_large_gap
    local_exponent_sum_sub_correction := h.local_exponent_sum_sub_correction
    coefficient_condition_3 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    reduction_of_canonical_height_hypotheses := fun l hl => ⟨⟨h_mem_1059 l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end w_arith.scalar_extension_condition_1
