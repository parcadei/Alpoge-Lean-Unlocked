import P.ExistsBoundedAnnihilatorOfAeval_M58032
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev directional_polynomial_function_condition (g r : ℕ) (R : Type) := Matrix (Fin r) (power_series_order_ideal g) R
def assemble_block_matrix (a : upper_half_plane_relation g R) (u v : is_projective_tensor_power g r R) (w : directional_polynomial_function_condition g r R) (c S : IteratedIdealBounds r R) (x : directional_polynomial_function_condition g r R) (y d : IteratedIdealBounds r R) : upper_half_plane_relation (g + r) R :=
  reindex (spe_100 g r) (spe_100 g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : upper_half_plane_relation g R) (u v u' v' : is_projective_tensor_power g r R) (w w' x x' : directional_polynomial_function_condition g r R) (c S y d c' S' y' d' : IteratedIdealBounds r R)
theorem nested_blocks_apply (p q) : assemble_block_matrix a u v w c S x y d (spe_100 g r p) (spe_100 g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [assemble_block_matrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem matrix_eq_of_reindexed_entries {A B : upper_half_plane_relation (g + r) R} (h : ∀ p q, A (spe_100 g r p) (spe_100 g r q) = B (spe_100 g r p) (spe_100 g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨q, rfl⟩ := (spe_100 g r).surjective j
  exact h p q
theorem assemble_block_matrix_eq_iff : assemble_block_matrix a u v w c S x y d = assemble_block_matrix a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [assemble_block_matrix, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem exists_block_assembly (A : upper_half_plane_relation (g + r) R) : ∃ a u v w c S x y d, A = assemble_block_matrix a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (spe_100 g r) (spe_100 g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [assemble_block_matrix, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem transpose_assemble_block_matrix : (assemble_block_matrix a u v w c S x y d)ᵀ = assemble_block_matrix aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := matrix_eq_of_reindexed_entries fun p q => by
  rw [transpose_apply, nested_blocks_apply, nested_blocks_apply]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem map_assemble_blocks {R' : Type} (f : R → R') : (assemble_block_matrix a u v w c S x y d).map f =
    assemble_block_matrix (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := matrix_eq_of_reindexed_entries fun p q => by
  rw [map_apply, nested_blocks_apply, nested_blocks_apply]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem assemble_block_matrix_first : algebraic_descent_of_valuation_tests (assemble_block_matrix a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [nested_blocks_apply _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), nested_blocks_apply _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    nested_blocks_apply _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), nested_blocks_apply _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem assemble_block_matrix_mul : assemble_block_matrix a u v w c S x y d * assemble_block_matrix a' u' v' w' c' S' x' y' d' =
    assemble_block_matrix (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := matrix_eq_of_reindexed_entries fun p q => by
  rw [Matrix.mul_apply, ← (spe_100 g r).sum_comp, nested_blocks_apply]
  simp only [nested_blocks_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem one_eq_assemble_block_matrix : (1 : upper_half_plane_relation (g + r) R) = assemble_block_matrix 1 0 0 0 1 0 0 0 1 := by simp [assemble_block_matrix]
theorem symplectic_form_eq_assemble : J (Fin (g + r)) R = assemble_block_matrix (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := matrix_eq_of_reindexed_entries fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [nested_blocks_apply]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem fixes_low_iff : (∀ j, assemble_block_matrix a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : upper_half_plane_relation (g + r) R) j p, (A *ᵥ low R g j) (spe_100 g r p) = A (spe_100 g r p) (spe_100 g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, assemble_block_matrix a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (assemble_block_matrix a u v w c S x y d *ᵥ low R g j) (spe_100 g r p) = (assemble_block_matrix 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (spe_100 g r p) := fun j => by
    rw [← one_eq_assemble_block_matrix, one_mulVec, funext_iff, (spe_100 g r).surjective.forall]
  simp only [h1, h, nested_blocks_apply]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem exists_symplectic_block_decomposition (α : upper_half_plane_relation (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = assemble_block_matrix a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := exists_block_assembly α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (fixes_low_iff ..).1 h'
    simp only [symplectic_form_eq_assemble, transpose_assemble_block_matrix, assemble_block_matrix_mul, assemble_block_matrix_eq_iff, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (fixes_low_iff ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [symplectic_form_eq_assemble, transpose_assemble_block_matrix, assemble_block_matrix_mul, assemble_block_matrix_eq_iff, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem transpose_symplectic_pullback : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem unipotent_block_matrix_formula {R : Type} [Field R] (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : IteratedIdealBounds r R) : rel_index_bound_and_finite_cover γ b c =
  assemble_block_matrix γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem lie_block_matrix_formula {R : Type} [Field R] (t : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) : bounded_aeval_of_common_denominator t a v S =
  assemble_block_matrix a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem cast_symplectic_pairing {k : Type} (v : is_projective_tensor_power g r ℤ) (X : Matrix (power_series_order_ideal g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have blo_104 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← blo_104]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem cast_integral_block_matrix (a : upper_half_plane_relation g ℤ) (v : is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ) : exists_derivation_over_algebraic_extension (assemble_block_matrix a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [exists_derivation_over_algebraic_extension, map_assemble_blocks, unipotent_block_matrix_formula, Matrix.map_neg _ Int.cast_neg, cast_symplectic_pairing, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, cast_symplectic_pairing]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem analytic_map_condition_holds : matrix_translation_half_bound := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : upper_half_plane_relation (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = rel_index_bound_and_finite_cover γ b c := fun R _ _ α => by
    rw [exists_symplectic_block_decomposition]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [unipotent_block_matrix_formula, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, transpose_symplectic_pullback, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, unipotent_block_matrix_formula γ b c⟩
      rw [transpose_sub, transpose_smul, transpose_symplectic_pullback, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [unipotent_block_matrix_formula, one_eq_assemble_block_matrix], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have eventually_eq_of_equal_invariants := SymplecticGroup.mem_iff'.1 hγ
    have derivation_coordinate_eq_sum : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have deriv_eq_sub_base_value : ∀ {k : Type} (X : Matrix (power_series_order_ideal g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eventually_eq_of_equal_invariants]
    refine ⟨assemble_block_matrix_first .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [unipotent_block_matrix_formula, assemble_block_matrix_mul, bilinear_operation_bound, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, deriv_eq_sub_base_value, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, deriv_eq_sub_base_value, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, derivation_coordinate_eq_sum]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (power_series_order_ideal g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [unipotent_block_matrix_formula, lie_block_matrix_formula, assemble_block_matrix_mul, bilinear_operation_bound, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, derivation_coordinate_eq_sum, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | laurent_series_compatible γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (exists_symplectic_block_decomposition γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ cast_integral_block_matrix a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, assemble_block_matrix_first], e'⟩
    · have blo_104 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, blo_104] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, transpose_symplectic_pullback, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have shifted_commutator_sandwich_eq_zero : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ transpose_symplectic_pullback b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : IteratedIdealBounds r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (exists_symplectic_block_decomposition _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := shifted_commutator_sandwich_eq_zero i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, cast_integral_block_matrix _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [shifted_commutator_sandwich_eq_zero j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end is_admissible_matrix.period_coordinate_list
