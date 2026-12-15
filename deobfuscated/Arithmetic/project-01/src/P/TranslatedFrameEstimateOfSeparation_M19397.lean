import P.ExistsEquivariantPeriodAction_M47078

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def assembled_period_matrix (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def translated_frame_estimate_of_separation {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem dot_product_eq_sum_blocks {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem reindex_block_diagonal_mul_vec {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem exists_frame_of_coordinates {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, translated_frame_estimate_of_separation ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [translated_frame_estimate_of_separation]⟩

omit [Fintype I] [DecidableEq I] in
theorem frame_nondegenerate_iff (a : auxiliary_index_type (Fin h)) : a ∈ NondegenerateAdjointRepresentation (Fin h) ↔ ∀ i, translated_frame_estimate_of_separation ε i a ∈ NondegenerateAdjointRepresentation (Fin g) := by
  simp only [NondegenerateAdjointRepresentation, translated_frame_estimate_of_separation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem adjoint_orbit_approximation_reindex (h_mem_2487 : ∀ i, Adj_101 (Ω i)) : Adj_101 (assembled_period_matrix ε Ω) := by
  have hs : (assembled_period_matrix ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_mem_2487 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (assembled_period_matrix ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [assembled_period_matrix, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dot_product_eq_sum_blocks ε]
  simp only [reindex_block_diagonal_mul_vec]
  refine Finset.sum_pos' (fun i _ => (h_mem_2487 i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_mem_2487 _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem translated_frame_separation_estimate (a b : auxiliary_index_type (Fin h)) : auxiliary_polynomial_substitution_1 a b = ∑ i, auxiliary_polynomial_substitution_1 (translated_frame_estimate_of_separation ε i a) (translated_frame_estimate_of_separation ε i b) := by
  simp only [auxiliary_polynomial_substitution_1, dot_product_eq_sum_blocks ε a.1, dot_product_eq_sum_blocks ε a.2, Finset.sum_sub_distrib, translated_frame_estimate_of_separation]

omit [DecidableEq I] in
theorem sym_eq_sum_projections (a b : V (Fin h)) : sym a b = ∑ i, sym (translated_frame_estimate_of_separation ε i a) (translated_frame_estimate_of_separation ε i b) := by
  simp only [sym, dot_product_eq_sum_blocks ε a.1, dot_product_eq_sum_blocks ε a.2, Finset.sum_sub_distrib, translated_frame_estimate_of_separation]

omit [DecidableEq I] in
theorem ex_sum_le_sum (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem exists_coordinate_projection : ∃ Q : auxiliary_index_type (Fin h) ⧸ NondegenerateAdjointRepresentation (Fin h) ≃+ (I → auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)),
    ∀ (a : auxiliary_index_type (Fin h)) i, Q a i = (translated_frame_estimate_of_separation ε i a : auxiliary_index_type (Fin g)) := by
  let φ : auxiliary_index_type (Fin h) →+ (I → auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (translated_frame_estimate_of_separation ε i a : auxiliary_index_type (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := exists_frame_of_coordinates ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : NondegenerateAdjointRepresentation (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [frame_nondegenerate_iff ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem period_function_prod_1 {F : I → V (Fin g) → ℂ} (hF : ∀ i, period_function_condition_1 (Ω i) (NondegenerateAdjointRepresentation _) q (F i)) :
    period_function_condition_1 (assembled_period_matrix ε Ω) (NondegenerateAdjointRepresentation _) q fun x => ∏ i, F i (translated_frame_estimate_of_separation ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => eve_101 (assembled_period_matrix ε Ω) a (ε.symm (k, i))) = eve_101 (Ω i) (translated_frame_estimate_of_separation ε i a) :=
    congrArg (· + complex_of_rooted_direction_system (translated_frame_estimate_of_separation ε i a).2) (reindex_block_diagonal_mul_vec ε Ω (complex_of_rooted_direction_system a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dot_product_eq_sum_blocks ε (complex_of_rooted_direction_system a.1), Finset.mul_sum, ex_sum_le_sum, Finset.prod_mul_distrib]
    rfl
  · simp only [trdeg_of_independent_coordinate_polynomials, sym_eq_sum_projections ε, Complex.ofReal_sum, Finset.mul_sum, ex_sum_le_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((frame_nondegenerate_iff ε l).1 hl i)) (translated_frame_estimate_of_separation ε i a)

omit [DecidableEq I] in
theorem product_translated_frames_ne_zero {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (translated_frame_estimate_of_separation ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := exists_frame_of_coordinates ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end NumberFieldEmbeddings_1
