import P.EtaleSolutionProductRatio_M07441

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def coefficient_bound_of_algebraic_independence {R : Type} [Field R] (a : R) (w : Fin n → R) : IteratedIdealBounds (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem coefficient_matrix_is_symm (a : R) (w : Fin n → R) : (coefficient_bound_of_algebraic_independence a w).IsSymm := isSymm_diagonal _
theorem total_degree_add_le_of_le (a a' : R) (w w' : Fin n → R) : coefficient_bound_of_algebraic_independence a w + coefficient_bound_of_algebraic_independence a' w' = coefficient_bound_of_algebraic_independence (a + a') (w + w') := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem coefficient_bound_smul (t a : R) (w : Fin n → R) : t • coefficient_bound_of_algebraic_independence a w = coefficient_bound_of_algebraic_independence (t * a) (t • w) := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem involution_succ_zero (t : R) : t • (single 0 0 1 : IteratedIdealBounds (n + 1) R) = coefficient_bound_of_algebraic_independence t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [coefficient_bound_of_algebraic_independence, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem coefficient_bound_map_1 {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (coefficient_bound_of_algebraic_independence a w).map f = coefficient_bound_of_algebraic_independence (f a) fun j => f (w j) := by
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem diagonal_apply_ne_1 (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : coefficient_bound_of_algebraic_independence a w i j = 0 := diagonal_apply_ne _ h
theorem diagonal_matrix_reconstruction [CharZero R] {s : IteratedIdealBounds (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = coefficient_bound_of_algebraic_independence (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [coefficient_bound_of_algebraic_independence, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, diagonal_apply_ne_1 _ _ e]
theorem eq_first_column_of_succ_eq_zero {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = commuting_span_involution_bound n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem exists_pairing_scalar (p q : power_series_order_ideal g → R) : ∃ t, bilinear_operation_bound (commuting_span_involution_bound n p) (commuting_span_involution_bound n q) = coefficient_bound_of_algebraic_independence t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [bilinear_operation_bound, Matrix.mul_assoc, Matrix.mul_assoc, mul_column_eq_column_mul_vec_1 (J (Fin g) R) p, mul_column_eq_column_mul_vec_1 (J (Fin g) R) q, transpose_mul_eq_dot_single, transpose_mul_eq_dot_single, ← sub_smul,
      involution_succ_zero]⟩
variable (R) in
def coordinate_column_map (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := commuting_span_involution_bound n
  map_add' := commuting_span_bound_add
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [commuting_span_involution_bound]
variable (R) in
def adjoin_right_coordinate_eq_one (n : ℕ) : (Fin n → R) →ₗ[R] IteratedIdealBounds (n + 1) R where
  toFun := coefficient_bound_of_algebraic_independence 0
  map_add' w w' := by rw [total_degree_add_le_of_le, add_zero]
  map_smul' t w := by rw [coefficient_bound_smul, mul_zero]; rfl
theorem mem_cone_iff_exists_smul {L : Submodule R (Fin n → R)} {s : IteratedIdealBounds (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : IteratedIdealBounds (n + 1) R)} ⊔ L.map (adjoin_right_coordinate_eq_one R n) ↔ ∃ w ∈ L, ∃ a, s = coefficient_bound_of_algebraic_independence a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : IteratedIdealBounds (n + 1) R) + adjoin_right_coordinate_eq_one R n w = coefficient_bound_of_algebraic_independence a w := fun a w => by
    rw [involution_succ_zero]
    exact (total_degree_add_le_of_le a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem extend_matrix_subspace_le (s : Set (Matrix μ ν ℚ)) :
    extend_matrix_subspace R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem extend_subspace_le_sup (U V : Submodule ℚ (Matrix μ ν ℚ)) : extend_matrix_subspace R (U ⊔ V) = extend_matrix_subspace R U ⊔ extend_matrix_subspace R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], extend_matrix_subspace_le,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem extend_subspace_map_eq_span {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    extend_matrix_subspace R (B.map f) = (rational_span R (B : Set (ι → ℚ))).map f' := by
  rw [extend_matrix_subspace, rational_span, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem extend_successor_subspace : extend_matrix_subspace R (successor_subspace n) = Submodule.span R {(single 0 0 1 : IteratedIdealBounds (n + 1) R)} := by
  rw [successor_subspace, extend_matrix_subspace_le, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem valuation_extension_estimate {ι : Type} [Fintype ι] (x : ι → R) : x ∈ rational_span R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def LocalMatrixAlgebraData (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := successor_subspace n ⊔ L.map (adjoin_right_coordinate_eq_one ℚ n)
theorem mem_matrix_algebra_iff {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ LocalMatrixAlgebraData L ↔ ∃ w ∈ L, ∃ a, s = coefficient_bound_of_algebraic_independence a w := mem_cone_iff_exists_smul
theorem mem_diagonal_extension_iff {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ extend_matrix_subspace ℂ (LocalMatrixAlgebraData L) ↔ ∃ w ∈ rational_span ℂ (L : Set (Fin n → ℚ)), ∃ a, s = coefficient_bound_of_algebraic_independence a w := by
  rw [LocalMatrixAlgebraData, extend_subspace_le_sup, extend_successor_subspace, extend_subspace_map_eq_span (adjoin_right_coordinate_eq_one ℚ n) (adjoin_right_coordinate_eq_one ℂ n) fun b =>
    (coefficient_bound_map_1 (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => coefficient_bound_of_algebraic_independence a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact mem_cone_iff_exists_smul
theorem mem_column_span_iff {B : Submodule ℚ (power_series_order_ideal g → ℚ)} {v} :
    v ∈ extend_matrix_subspace ℝ (B.map (coordinate_column_map ℚ (power_series_order_ideal g) n)) ↔ ∃ x ∈ rational_span ℝ (B : Set (power_series_order_ideal g → ℚ)), commuting_span_involution_bound n x = v := by
  rw [extend_subspace_map_eq_span (coordinate_column_map ℚ (power_series_order_ideal g) n) (coordinate_column_map ℝ (power_series_order_ideal g) n) fun b => map_span_matrix _ Rat.cast_zero b]
  rfl
theorem exi_200 {𝔥 : Lie g} (h : upper_half_plane_condition_1 𝔥) {B : Submodule ℚ (power_series_order_ideal g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : IndicatorDecomposition 𝔥 (B.map (coordinate_column_map ℚ (power_series_order_ideal g) n)) (LocalMatrixAlgebraData L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := mem_matrix_algebra_iff.1 hS
    exact coefficient_matrix_is_symm a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (mul_column_eq_column_mul_vec_1 a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact mem_matrix_algebra_iff.2 ⟨0, zero_mem L, exists_pairing_scalar b b'⟩
theorem finrank_power_series_image : Module.finrank ℚ ((⊤ : Submodule ℚ (power_series_order_ideal g → ℚ)).map (coordinate_column_map ℚ (power_series_order_ideal g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := coordinate_column_map ℚ (power_series_order_ideal g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem finrank_local_matrix : Module.finrank ℚ (LocalMatrixAlgebraData (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : LocalMatrixAlgebraData (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [mem_matrix_algebra_iff]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, diagonal_matrix_reconstruction fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem exists_integer_period_shift (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, eta_100 (fun j => eval_product_coeff_relation (u j)) = coefficient_bound_of_algebraic_independence 0 u + coefficient_bound_of_algebraic_independence 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [total_degree_add_le_of_le, add_zero, eta_100, coefficient_bound_of_algebraic_independence]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [eval_product_coeff_relation, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem quadratic_exp_invariant_int_shift (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : WittCoordinateLift (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (exi_110 o j : ℂ)) ⬝ᵥ (s + coefficient_bound_of_algebraic_independence 0 fun j => (k j : ℂ)) *ᵥ (fun j => (exi_110 o j : ℂ)) / 2) =
      ex ((fun j => (exi_110 o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (exi_110 o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (exi_110 o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [exi_110]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [exi_110, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (coefficient_bound_of_algebraic_independence 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [coefficient_bound_of_algebraic_independence, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end is_admissible_matrix.subfield_descent
