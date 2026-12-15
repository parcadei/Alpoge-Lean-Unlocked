import P.IsAlgebraicOfPolynomialRelation_M56348
import P.ExistsComplexAutomorphismExtending_M52192
import P.ExistsIntegralTupleNonvanishing_M09199
import P.FgAdjoinAndIsTranscendenceBasis_M10022

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors.I
open NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) (y : κ' → ℂ)

theorem valuation_le_factorial_exp_bound (i) : ν (x i) ≤ sum_sq_norm_inner_matrix_mul_vec_eq ν x := Finset.le_sup (f := fun i => ν (x i)) (Finset.mem_univ i)
theorem factorial_exp_bound_le_log_sum {ν : ℂ →*₀ Γ} {x : κ → ℂ} {b} (h : ∀ i, ν (x i) ≤ b) : sum_sq_norm_inner_matrix_mul_vec_eq ν x ≤ b := Finset.sup_le fun i _ => h i
theorem exists_normalized_weight_coordinates_1 [Nonempty κ] : ∃ i, sum_sq_norm_inner_matrix_mul_vec_eq ν x = ν (x i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2

theorem factorial_exp_bound_prod [Nonempty κ] [Nonempty κ'] : sum_sq_norm_inner_matrix_mul_vec_eq ν (fun p : κ × κ' => x p.1 * y p.2) = sum_sq_norm_inner_matrix_mul_vec_eq ν x * sum_sq_norm_inner_matrix_mul_vec_eq ν y := by
  obtain ⟨i, hi⟩ := exists_normalized_weight_coordinates_1 ν x
  obtain ⟨j, hj⟩ := exists_normalized_weight_coordinates_1 ν y
  exact (factorial_exp_bound_le_log_sum fun p => (map_mul ν _ _).trans_le (mul_le_mul' (valuation_le_factorial_exp_bound ν x _) (valuation_le_factorial_exp_bound ν y _))).antisymm
    (by rw [hi, hj, ← map_mul]; exact valuation_le_factorial_exp_bound ν (fun p : κ × κ' => x p.1 * y p.2) (i, j))

theorem complexity_and_degree_pow_le [Nonempty κ] (n : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq ν (x ^ n) = sum_sq_norm_inner_matrix_mul_vec_eq ν x ^ n := by
  obtain ⟨i, hi⟩ := exists_normalized_weight_coordinates_1 ν x
  exact (factorial_exp_bound_le_log_sum fun p => (map_pow ν _ _).trans_le (pow_le_pow_left' (valuation_le_factorial_exp_bound ν x _) n)).antisymm
    (by rw [hi, ← map_pow]; exact valuation_le_factorial_exp_bound ν (x ^ n) i)

theorem factorial_bound_smul [Nonempty κ] (s : ℂ) : sum_sq_norm_inner_matrix_mul_vec_eq ν (s • x) = ν s * sum_sq_norm_inner_matrix_mul_vec_eq ν x := by
  obtain ⟨i, hi⟩ := exists_normalized_weight_coordinates_1 ν x
  exact (factorial_exp_bound_le_log_sum fun p => (map_mul ν _ _).trans_le (mul_le_mul' le_rfl (valuation_le_factorial_exp_bound ν x _))).antisymm
    (by rw [hi, ← map_mul]; exact valuation_le_factorial_exp_bound ν (s • x) i)

end

theorem valuation_le_of_tuple_domination {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (O : ValuationSubring ℂ) {b}
    (hy : ∀ j, O.valuation (y j) ≤ b) (i) : O.valuation (x i) ≤ b := by
  have := h _ O.valuation.toMonoidWithZeroHom 1 ⟨le_rfl, fun a b => (O.valuation.map_add a b).trans_eq (one_mul _).symm⟩
  rw [one_pow, one_mul] at this
  exact ((valuation_le_factorial_exp_bound _ x i).trans this).trans (factorial_exp_bound_le_log_sum hy)

theorem dependent_of_tuple_le {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (hy : is_dependent_over_set y) : is_dependent_over_set x := fun i =>
  (isIntegral_trans (A := algebraicClosure ℚ ℂ) _ ((SiegelGeometry.scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO =>
    (O.valuation_le_one_iff _).1 (valuation_le_of_tuple_domination h O (fun j => (O.valuation_le_one_iff _).2
      (hO ⟨_, mem_algebraicClosure_iff.2 (hy j)⟩)) i))).isAlgebraic

theorem exists_bounded_conjugate_fields {x : κ → ℂ} {y : κ' → ℂ} (hx : is_dependent_over_set x) (hy : is_dependent_over_set y) : ∃ (K : Equ_100) (_ : NumberField K) (a : κ → K) (b : κ' → K),
    (x = fun i => (a i : ℂ)) ∧ y = fun i => (b i : ℂ) := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range (Sum.elim x y))
    (Set.forall_mem_range.2 (Sum.forall.2 ⟨fun i => (hx i).isIntegral, fun i => (hy i).isIntegral⟩))
  exact ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), ⟨⟩,
    fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩,
    fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩, rfl, rfl⟩

theorem normalized_coordinate_ratio {K : Equ_100} [NumberField K] {a : κ → K} {x : κ → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (e : s • x = fun i => (a i : ℂ)) : a ≠ 0 ∧ eval_germ_hom x (Height.logHeight a / Module.finrank ℚ K) :=
  have : a ≠ 0 := fun h => smul_ne_zero s0 x0 (by rw [e, h]; rfl)
  ⟨this, K, ‹_›, a, s⁻¹, inv_ne_zero s0, this, fun i => (eq_inv_mul_iff_mul_eq₀ s0).2 (congrFun e i),
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).symm⟩

theorem norm_condition_sup {K : Type} [Field K] [NumberField K] {a : κ → K} (h : a ≠ 0) :
    (fun v : FinitePlace K => ⨆ i, v (a i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty κ := ⟨i⟩
  refine (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset fun v wed_100 =>
    by_contra fun n => wed_100 ?_
  replace n : ∀ j, a j ≠ 0 → v (a j) = 1 := fun j h => by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨j, h⟩, m⟩)
  exact (ciSup_le fun j => (eq_or_ne (a j) 0).elim (fun h => by simp [h]) fun h => (n j h).le).antisymm
    (Finite.le_ciSup_of_le i (n i hi).ge)

theorem log_height_le_of_comparison (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) {K : Equ_100} [NumberField K] {a : κ → K} {b : κ' → K} {e} (a0 : a ≠ 0) (exi_122 : b ≠ 0)
    (h : Le e (fun i => (a i : ℂ)) fun i => (b i : ℂ)) :
    Height.logHeight a ≤ Height.logHeight b + e * Module.finrank ℚ K := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 exi_122
  have : Nonempty κ := (Function.ne_iff.1 a0).nonempty
  have : Nonempty κ' := ⟨j₀⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _), Real.exp_add,
    Height.logHeight_eq_log_mulHeight, Real.exp_log (Height.mulHeight_pos _), mulHeight_eq a0, mulHeight_eq exi_122,
    mul_comm (e : ℝ), Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, mul_right_comm,
    ← Finset.prod_mul_distrib]
  have p : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have p' : ∀ v : FinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => pow_nonneg (p v) v.mult)
    (g := fun v => (⨆ i, v (b i)) ^ v.mult * Real.exp e ^ v.mult) fun v _ => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (p v) (ciSup_le fun i => ?_) _
      obtain ⟨σ, hσ⟩ := MatrixSubmoduleGeometry.exists_complex_automorphism_extending c1 K v.embedding.toRatAlgHom
      have k : ∀ z : K, (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom z : ℝ) = v z := fun z =>
        (congrArg norm (hσ z)).trans (v.norm_embedding_eq z)
      obtain ⟨j, e1⟩ := exists_normalized_weight_coordinates_1 (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) fun i => (b i : ℂ)
      have := NNReal.coe_le_coe.2 ((valuation_le_factorial_exp_bound _ _ i).trans (h _ (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) 2 ⟨one_le_two,
        fun x y => ((congrArg nnnorm (map_add σ x y)).trans_le (nnnorm_add_le _ _)).trans
          ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)⟩))
      rw [e1, NNReal.coe_mul, k, k, mul_comm, NNReal.coe_pow, NNReal.coe_ofNat] at this
      refine this.trans (mul_le_mul (Finite.le_ciSup (fun i => v (b i)) j) ?_ (by positivity)
        (Real.iSup_nonneg fun i => apply_nonneg v _))
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
  refine mul_le_mul this (finprod_le_finprod₀ (norm_condition_sup a0) p' (norm_condition_sup exi_122) fun v => ciSup_le fun i => ?_)
    (finprod_nonneg p') ((Finset.prod_nonneg fun v _ => pow_nonneg (p v) _).trans this)
  obtain ⟨O, hO⟩ := SiegelGeometry.ArithmeticMatrixTheory.exists_valuation_subring_comap (algebraMap K ℂ)
    { carrier := {z | v z ≤ 1}
      mul_mem' := fun {x y} hx hy => (map_mul v x y).trans_le (mul_le_one₀ hx (apply_nonneg v _) hy)
      one_mem' := (map_one v).le
      add_mem' := fun {x y} hx hy => (v.add_le x y).trans (max_le hx hy)
      zero_mem' := (map_zero v).trans_le zero_le_one
      neg_mem' := fun {x} hx => (v.1.map_neg x).trans_le hx
      mem_or_inv_mem' := fun x => (le_total (v x) 1).imp_right fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h) }
  obtain ⟨j, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (b j)) Finset.univ_nonempty
  have q := (v.1.pos hj).trans_le (hm j₀ (Finset.mem_univ _))
  have k : ∀ z : K, O.valuation z ≤ O.valuation (b j) ↔ v z ≤ v (b j) := fun z => by
    rw [← div_le_one₀ q, ← map_div₀, ← div_le_one₀ ((Valuation.pos_iff _).2
      (ZeroMemClass.coe_eq_zero.not.2 (v.1.pos_iff.1 q))), ← map_div₀, O.valuation_le_one_iff]
    exact SetLike.ext_iff.1 hO (z / b j)
  exact ((k _).1 (valuation_le_of_tuple_domination h O (fun l => (k _).2 (hm l (Finset.mem_univ _))) i)).trans
    (Finite.le_ciSup (fun i => v (b i)) j)

theorem ad_action_eq_commutator (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (h0 : integral_differential_tensor_lattice) : intermediate_field_relation_hypothesis := by
  have q : ∀ {κ : Type} [Fintype κ] {v : κ → ℂ} {t}, eval_germ_hom v t → complex_vector_height v = t := fun h => ((h0.1 _ _).1 _ h).1
  refine ⟨fun κ κ' _ _ x y e h => ⟨dependent_of_tuple_le h, fun hy x0 => ?_⟩, fun κ _ x ⟨t, hx⟩ => ?_, fun κ κ' _ _ x y hx hy => ?_⟩
  · obtain ⟨frame_residual, s, s0, hs⟩ := exists_nonzero_dependent_rescaling hy
    have : Nonempty κ := (Function.ne_iff.1 x0).nonempty
    have : Nonempty κ' := (Function.ne_iff.1 frame_residual).nonempty
    replace h : Le e (s • x) (s • y) := fun Γ _ ν t p => by
      rw [factorial_bound_smul, factorial_bound_smul, mul_left_comm]
      exact mul_le_mul' le_rfl (h Γ ν t p)
    obtain ⟨K, _, a, b, e1, e2⟩ := exists_bounded_conjugate_fields (dependent_of_tuple_le h hs) hs
    obtain ⟨a0, ha⟩ := normalized_coordinate_ratio s0 x0 e1
    obtain ⟨exi_122, hb⟩ := normalized_coordinate_ratio s0 frame_residual e2
    have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨⟨_, ha⟩, ?_⟩
    rw [q ha, q hb, div_add' _ _ _ d.ne', div_le_div_iff_of_pos_right d]
    rw [e1, e2] at h
    exact log_height_le_of_comparison c1 a0 exi_122 h
  · rw [q hx]
    obtain ⟨K, _, a, r, tendsto_inv_pow_at_top_zero, a0, e, h⟩ := hx
    refine ⟨fun s s0 => (and_iff_left_of_imp q).2 ⟨K, ‹_›, a, s * r, mul_ne_zero s0 tendsto_inv_pow_at_top_zero, a0, fun i => by
      rw [mul_assoc, ← e]; rfl, h⟩ |>.imp_left fun h => ⟨_, h⟩, fun n => (and_iff_left_of_imp q).2
        ⟨K, ‹_›, a ^ n, r ^ n, pow_ne_zero _ tendsto_inv_pow_at_top_zero, Function.ne_iff.2 ((Function.ne_iff.1 a0).imp fun i => pow_ne_zero n),
          fun i => by rw [Pi.pow_apply, e, mul_pow]; rfl, by rw [Height.logHeight_pow, h, mul_assoc]⟩
            |>.imp_left fun h => ⟨_, h⟩⟩
  · obtain ⟨x0, s, s0, hs⟩ := exists_nonzero_dependent_rescaling hx
    obtain ⟨frame_residual, r, tendsto_inv_pow_at_top_zero, hr⟩ := exists_nonzero_dependent_rescaling hy
    obtain ⟨K, _, a, b, e1, e2⟩ := exists_bounded_conjugate_fields hs hr
    obtain ⟨a0, ha⟩ := normalized_coordinate_ratio s0 x0 e1
    obtain ⟨exi_122, hb⟩ := normalized_coordinate_ratio tendsto_inv_pow_at_top_zero frame_residual e2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 frame_residual
    have := (normalized_coordinate_ratio (a := fun p : κ × κ' => a p.1 * b p.2) (x := fun p => x p.1 * y p.2) (mul_ne_zero s0 tendsto_inv_pow_at_top_zero)
      (Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩) (funext fun p => (mul_mul_mul_comm _ _ _ _).trans
        (congrArg₂ _ (congrFun e1 p.1) (congrFun e2 p.2)))).2
    exact ⟨⟨_, this⟩, by rw [q this, q ha, q hb, Height.logHeight_fun_mul_eq a0 exi_122, add_div]⟩

end is_admissible_matrix.complex_span_of_rational_vectors.I
