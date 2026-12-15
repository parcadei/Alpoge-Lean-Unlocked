import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false

open Matrix SiegelGeometry

namespace is_admissible_matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem reindex_inl_inl (i : Fin g) : spe_100 g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem reindex_inl_inr (i : Fin g) : spe_100 g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem reindex_middle_block (j : Fin r) : spe_100 g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem reindex_inr_inr_1 (j : Fin r) : spe_100 g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem reindex_block_matrix_1 {R : Type} [Field R] (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (v' : Matrix (Fin r) (power_series_order_ideal g) R)
    (S c d : IteratedIdealBounds r R) (x y : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) :
    eval_sum_elim_eq_algebra_map_mul a v v' S c d (spe_100 g r x) (spe_100 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [eval_sum_elim_eq_algebra_map_mul, Matrix.reindex_apply]

theorem bilinear_ext_specialization {R : Type} {A B : upper_half_plane_relation (g + r) R} (h : ∀ x y, A (spe_100 g r x) (spe_100 g r y) = B (spe_100 g r x) (spe_100 g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  exact h x y

theorem block_coordinates_add_smul {R : Type} [Field R] (c c' t : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R) :
    bounded_aeval_of_common_denominator c a v S + t • bounded_aeval_of_common_denominator c' a' v' S' = bounded_aeval_of_common_denominator (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine bilinear_ext_specialization fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, bounded_aeval_of_common_denominator, reindex_block_matrix_1, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem block_matrix_middle {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    algebraic_descent_of_valuation_tests (bounded_aeval_of_common_denominator c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = spe_100 g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = spe_100 g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [algebraic_descent_of_valuation_tests, Matrix.submatrix_apply, hi, hj, bounded_aeval_of_common_denominator, reindex_block_matrix_1, fromBlocks_apply₁₁]

theorem bilinear_operation_symm {R : Type} [Field R] (p q : is_projective_tensor_power g r R) : (bilinear_operation_bound p q).IsSymm := by
  rw [Matrix.IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem block_coordinates_eq_iff {R : Type} [Field R] (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R) :
    bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (spe_100 g r x)) (spe_100 g r y)
        simpa only [bounded_aeval_of_common_denominator, reindex_block_matrix_1] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine bilinear_ext_specialization fun x y => ?_
      simp only [bounded_aeval_of_common_denominator, reindex_block_matrix_1]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem block_action_mul {R : Type} [Field R] (A B : upper_half_plane_relation (g + r) R) (x y : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (spe_100 g r x) (spe_100 g r y) = ∑ z : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r), A (spe_100 g r x) (spe_100 g r z) * B (spe_100 g r z) (spe_100 g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (spe_100 g r) _ _ fun z => rfl).symm

theorem reindex_matrix_mul {R : Type} [Field R] (X Y : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (spe_100 g r) (spe_100 g r) X * reindex (spe_100 g r) (spe_100 g r) Y = reindex (spe_100 g r) (spe_100 g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem reindex_sub {R : Type} [Field R] (X Y : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (spe_100 g r) (spe_100 g r) X - reindex (spe_100 g r) (spe_100 g r) Y = reindex (spe_100 g r) (spe_100 g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem zero_cols_mul_zero_rows {R : Type} [Field R] (v : is_projective_tensor_power g r R) (w : Matrix (Fin r) (power_series_order_ideal g) R) :
    fromCols (0 : is_projective_tensor_power g r R) v * fromRows w (0 : Matrix (Fin r) (power_series_order_ideal g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_zero_cols {R : Type} [Field R] (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) :
    a * fromCols (0 : is_projective_tensor_power g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem zero_cols_mul_upper {R : Type} [Field R] (v : is_projective_tensor_power g r R) (P Q D : IteratedIdealBounds r R) :
    fromCols (0 : is_projective_tensor_power g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem zero_rows_mul {R : Type} [Field R] (w : Matrix (Fin r) (power_series_order_ideal g) R) (a : upper_half_plane_relation g R) :
    fromRows w (0 : Matrix (Fin r) (power_series_order_ideal g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem upper_mul_zero_rows {R : Type} [Field R] (P Q D : IteratedIdealBounds r R) (w : Matrix (Fin r) (power_series_order_ideal g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (power_series_order_ideal g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem zero_rows_mul_zero_cols {R : Type} [Field R] (w : Matrix (Fin r) (power_series_order_ideal g) R) (v : is_projective_tensor_power g r R) :
    fromRows w (0 : Matrix (Fin r) (power_series_order_ideal g) R) * fromCols (0 : is_projective_tensor_power g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem block_parameter_mul {R : Type} [Field R] (c c' : R) (a a' : upper_half_plane_relation g R) (v v' : is_projective_tensor_power g r R) (S S' : IteratedIdealBounds r R)
    (ha : PlaceSpecialization a) (ha' : PlaceSpecialization a') :
    bounded_aeval_of_common_denominator c a v S * bounded_aeval_of_common_denominator c' a' v' S' - bounded_aeval_of_common_denominator c' a' v' S' * bounded_aeval_of_common_denominator c a v S =
      bounded_aeval_of_common_denominator 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S') := by
  have h_loc_2793 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have h_loc_11635 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have h_le_2234 : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, h_loc_2793, h_loc_11635, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (spe_100 g r) (spe_100 g r) _ * reindex (spe_100 g r) (spe_100 g r) _ - reindex (spe_100 g r) (spe_100 g r) _ * reindex (spe_100 g r) (spe_100 g r) _ =
    reindex (spe_100 g r) (spe_100 g r) _
  rw [reindex_matrix_mul, reindex_matrix_mul, reindex_sub]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [zero_cols_mul_zero_rows, mul_zero_cols, zero_cols_mul_upper, zero_rows_mul, upper_mul_zero_rows, zero_rows_mul_zero_cols, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun h_le_2234 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [bilinear_operation_bound, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem block_parameter_zero {R : Type} [Field R] : bounded_aeval_of_common_denominator (0 : R) (0 : upper_half_plane_relation g R) (0 : is_projective_tensor_power g r R) 0 = 0 := by
  refine bilinear_ext_specialization fun x y => ?_
  simp only [bounded_aeval_of_common_denominator, reindex_block_matrix_1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem place_specialization_zero {R : Type} [Field R] : PlaceSpecialization (0 : upper_half_plane_relation g R) := by simp [PlaceSpecialization]

theorem common_denominator_scale {R : Type} [Field R] (t c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    t • bounded_aeval_of_common_denominator c a v S = bounded_aeval_of_common_denominator (t * c) (t • a) (t • v) (t • S) := by
  have := block_coordinates_add_smul 0 c t 0 a 0 v 0 S
  rw [block_parameter_zero, zero_add] at this
  rw [this]; simp

theorem common_denominator_zero_blocks (S : IteratedIdealBounds r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = bounded_aeval_of_common_denominator (0 : ℚ) 0 (0 : is_projective_tensor_power g r ℚ) S := by
  refine bilinear_ext_specialization fun x y => ?_
  simp only [bounded_aeval_of_common_denominator, reindex_block_matrix_1]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [reindex_inl_inl, reindex_inl_inr, reindex_middle_block, reindex_inr_inr_1, reindex_apply]

theorem mem_doubled_coordinates_iff (𝔲 : Sub r) (A : upper_half_plane_relation (g + r) ℚ) : A ∈ bounded_doubled_coordinates g 𝔲 ↔ ∃ S ∈ 𝔲, A = bounded_aeval_of_common_denominator 0 0 0 S := by
  let K : LieSubalgebra ℚ (upper_half_plane_relation (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = bounded_aeval_of_common_denominator (0 : ℚ) 0 (0 : is_projective_tensor_power g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := block_coordinates_add_smul (0 : ℚ) 0 1 (0 : upper_half_plane_relation g ℚ) 0 (0 : is_projective_tensor_power g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, block_parameter_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [common_denominator_scale]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, block_parameter_mul _ _ _ _ _ _ _ _ place_specialization_zero place_specialization_zero]
        simp [bilinear_operation_bound] }
  have hK : bounded_doubled_coordinates g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, common_denominator_zero_blocks S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← common_denominator_zero_blocks]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem block_data_projections (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) (hT : IndicatorDecomposition 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S) ∧
      ad_sq_sub_two_i_smul_ad_eq_zero (mk ε 𝔥 B L) = 𝔥 ∧ analytic_composition_bound (mk ε 𝔥 B L) = B ∧ ana_101 (mk ε 𝔥 B L) = L := by
  obtain ⟨commuting_matrix_polynomial_relation, -, hav, h_loc_1268⟩ := hT
  let K : LieSubalgebra ℚ (upper_half_plane_relation (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, wed_100, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem wed_100 hv',
          S + S', add_mem hS hS', ?_⟩
        have := block_coordinates_add_smul c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, block_parameter_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, wed_100, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t wed_100,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact common_denominator_scale t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, wed_100, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          bilinear_operation_bound v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v wed_100)) (Submodule.smul_mem _ _ wed_100))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (h_loc_1268 v wed_100 v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact block_parameter_mul c c' a a' v v' S S' (commuting_matrix_polynomial_relation a ha) (commuting_matrix_polynomial_relation a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = bounded_aeval_of_common_denominator c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have h_loc_4613 : {a | bounded_aeval_of_common_denominator (0 : ℚ) a (0 : is_projective_tensor_power g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (upper_half_plane_relation g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(block_coordinates_eq_iff _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | bounded_aeval_of_common_denominator (0 : ℚ) a (0 : is_projective_tensor_power g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [h_loc_4613, LieSubalgebra.lieSpan_eq]
  · have h_loc_4613 : {v | bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (is_projective_tensor_power g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(block_coordinates_eq_iff _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro wed_100; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, wed_100, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [h_loc_4613, Submodule.span_eq]
  · have h_loc_4613 : {S | bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (IteratedIdealBounds r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(block_coordinates_eq_iff _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | bounded_aeval_of_common_denominator (0 : ℚ) (0 : upper_half_plane_relation g ℚ) (0 : is_projective_tensor_power g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [h_loc_4613, Submodule.span_eq]

def doubled_block_matrix (g r : ℕ) (R : Type) [Field R] : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : IteratedIdealBounds r R) (-1) 1 0)

theorem block_form_reindex_apply {R : Type} [Field R] (x y : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (spe_100 g r x) (spe_100 g r y) = doubled_block_matrix g r R x y := by
  have eva_108 : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => eva_108 i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [doubled_block_matrix, J, reindex_inl_inl, reindex_inl_inr, reindex_middle_block, reindex_inr_inr_1, Matrix.one_apply, eva_108, hne']

theorem block_form_reindex {R : Type} [Field R] : J (Fin (g + r)) R = reindex (spe_100 g r) (spe_100 g r) (doubled_block_matrix g r R) :=
  bilinear_ext_specialization fun x y => by rw [block_form_reindex_apply]; simp [reindex_apply]

theorem reindex_lie_iff {R : Type} [Field R] (X : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) :
    PlaceSpecialization (reindex (spe_100 g r) (spe_100 g r) X) ↔ Xᵀ * doubled_block_matrix g r R + doubled_block_matrix g r R * X = 0 := by
  unfold PlaceSpecialization
  rw [block_form_reindex, transpose_reindex, reindex_matrix_mul, reindex_matrix_mul]
  constructor
  · intro h
    have h2 : reindex (spe_100 g r) (spe_100 g r) (Xᵀ * doubled_block_matrix g r R + doubled_block_matrix g r R * X) = reindex (spe_100 g r) (spe_100 g r) 0 := by
      have e0 : (reindex (spe_100 g r) (spe_100 g r)) (0 : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (spe_100 g r) (spe_100 g r)).injective h2
  · intro h
    have h2 : reindex (spe_100 g r) (spe_100 g r) (Xᵀ * doubled_block_matrix g r R) + reindex (spe_100 g r) (spe_100 g r) (doubled_block_matrix g r R * X) =
        reindex (spe_100 g r) (spe_100 g r) (Xᵀ * doubled_block_matrix g r R + doubled_block_matrix g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem specialization_block_matrix {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R)
    (ha : PlaceSpecialization a) (hS : S.IsSymm) : PlaceSpecialization (bounded_aeval_of_common_denominator c a v S) := by
  have blo_104 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show PlaceSpecialization (reindex (spe_100 g r) (spe_100 g r) _)
  rw [reindex_lie_iff, doubled_block_matrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [PlaceSpecialization] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => blo_104 m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem reindex_matrix_column {R : Type} [Field R] (M : upper_half_plane_relation (g + r) R) (j : Fin r) (x : power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (spe_100 g r x) = M (spe_100 g r x) (spe_100 g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, reindex_middle_block]

theorem block_matrix_mul_low {R : Type} [Field R] (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) (j : Fin r) :
    bounded_aeval_of_common_denominator c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  rw [reindex_matrix_column, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (spe_100 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (spe_100 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(spe_100 g r).injective.eq_iff]
  rw [hl]
  simp only [bounded_aeval_of_common_denominator, reindex_block_matrix_1]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem exists_block_matrix_decomposition {R : Type} [Field R] (A : upper_half_plane_relation (g + r) R) (c : R) (hA : PlaceSpecialization A)
    (hei_109 : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S := by
  have blo_104 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (spe_100 g r) (spe_100 g r) with hX
  have h_le_5470 : A = reindex (spe_100 g r) (spe_100 g r) X := by ext i j; simp [hX, reindex_apply]
  have commuting_matrix_polynomial_relation : Xᵀ * doubled_block_matrix g r R + doubled_block_matrix g r R * X = 0 := (reindex_lie_iff X).1 (h_le_5470 ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (hei_109 j) (spe_100 g r x)
    rw [reindex_matrix_column, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (spe_100 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (spe_100 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(spe_100 g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, doubled_block_matrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at commuting_matrix_polynomial_relation
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at commuting_matrix_polynomial_relation
  rw [show (0 : Matrix (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) (power_series_order_ideal g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at commuting_matrix_polynomial_relation
  obtain ⟨e1, e2, -, finite_prime_condition_of_max_valuation_diff⟩ := commuting_matrix_polynomial_relation
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun finite_prime_condition_of_max_valuation_diff (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [h_le_5470]
    show reindex (spe_100 g r) (spe_100 g r) X = reindex (spe_100 g r) (spe_100 g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => blo_104 y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun finite_prime_condition_of_max_valuation_diff (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem analytic_continuation : block_coordinate_linearity_and_recovery := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨block_coordinates_add_smul c c' t a a' v v' S S', block_coordinates_eq_iff c c' a a' v v' S S',
    block_matrix_middle c a v S, bilinear_operation_symm v v', fun ha ha' => block_parameter_mul c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => exists_block_matrix_decomposition A c h.1 h.2, ?_⟩, fun 𝔲 A => mem_doubled_coordinates_iff 𝔲 A, fun ε 𝔥 B L hT => block_data_projections ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨specialization_block_matrix c a v S ha hS, block_matrix_mul_low c a v S⟩

end is_admissible_matrix
