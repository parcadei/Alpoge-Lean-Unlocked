import P.LogarithmicBoundOfIdealCondition_M89471

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem linear_independent_of_trace_dual {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this

private theorem repr_eq_trace_mul (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm

private theorem integral_family_of_mem_closure {ι : Type} (c : ι → 𝓞 F) {S : Set F}
    (hS : ∀ x ∈ S, integral_family_condition c x) {g : F} (hg : g ∈ AddSubgroup.closure S) : integral_family_condition c g := by
  unfold integral_family_condition at hS ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [neg_mul, map_neg, hm]; push_cast; ring⟩

private theorem mem_trace_dual_lattice (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : integral_family_condition w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [repr_eq_trace_mul v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m

private theorem abs_trace_le_finrank_mul_height (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ :=
        (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private theorem discriminant_bound_of_house (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
    (hb : ∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) (hG : 0 ≤ G) :
    |((Algebra.discr ℚ (fun i => (b i : F)) : ℚ) : ℝ)| ≤
      (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := by
  have hentry : ∀ i j, |((Algebra.traceMatrix ℚ (fun i => (b i : F))).map
      (Rat.castHom ℝ) i j)| ≤ finrank ℚ F * (2 * G) ^ 2 := by
    intro i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Rat.coe_castHom]
    refine (abs_trace_le_finrank_mul_height _).trans ?_
    gcongr
    calc house ((b i : F) * b j) ≤ house (b i : F) * house (b j : F) := house_mul_le _ _
      _ ≤ (2 * G) * (2 * G) := mul_le_mul (hb i) (hb j) (house_nonneg _) (by linarith)
      _ = (2 * G) ^ 2 := (sq _).symm
  have dif_105 := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [Fintype.card_fin, nsmul_eq_mul] at dif_105
  rw [Algebra.discr_def, ← Rat.coe_castHom, RingHom.map_det]
  exact dif_105

theorem integral_finset_bound : bounded_integral_family_representatives := by
  classical
  intro F _ _ b G hb
  obtain ⟨h_loc_2879, b', h_loc_16134, -⟩ := hb
  have hd : 0 < finrank ℚ F := finrank_pos
  have : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, hd⟩⟩
  have hG : 0 ≤ G := by
    have := h_loc_2879 ⟨0, hd⟩
    linarith [house_nonneg ((b ⟨0, hd⟩ : 𝓞 F) : F)]
  have hcard : Fintype.card (Fin (finrank ℚ F)) = finrank ℚ F := Fintype.card_fin _
  have h_loc_2780 : ∀ i j, Algebra.trace ℚ F ((b i : F) * b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, h_loc_16134 j i]
    simp [eq_comm]
  let map_polynomial_family_comp : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linear_independent_of_trace_dual h_loc_16134) hcard
  let finite_closure_of_mul_sub_mul : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linear_independent_of_trace_dual h_loc_2780) hcard
  have h_ne_zero_1195 : ∀ i, map_polynomial_family_comp i = b' i := fun i => by simp [map_polynomial_family_comp]
  have hbf : ⇑finite_closure_of_mul_sub_mul = fun i => (b i : F) := by ext i; simp [finite_closure_of_mul_sub_mul]
  have h_loc_15246 : ∀ i j, Algebra.trace ℚ F (map_polynomial_family_comp i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_ne_zero_1195]
    exact h_loc_16134 i j
  let matrix_radius_condition : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv map_polynomial_family_comp)
  let has_normalized_inverse_data : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) matrix_radius_condition
  have h_le_2249 : ∀ i j, Algebra.trace ℚ F (matrix_radius_condition i * has_normalized_inverse_data j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) matrix_radius_condition j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have h_loc_23009 : ∀ j, integral_family_condition (id : 𝓞 F → 𝓞 F) (has_normalized_inverse_data j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv map_polynomial_family_comp).symm j), ?_⟩
    change Algebra.trace ℚ F (has_normalized_inverse_data j * (y : F)) = _
    rw [mul_comm, ← repr_eq_trace_mul matrix_radius_condition has_normalized_inverse_data h_le_2249]
    simp [matrix_radius_condition]
  set L₁ : AddSubgroup F := AddSubgroup.closure (Set.range has_normalized_inverse_data) with h_arg_14033
  set L₂ : AddSubgroup F := AddSubgroup.closure (Set.range map_polynomial_family_comp) with h_arg_13062
  have hmem : ∀ g, integral_family_condition b g → g ∈ L₂ := fun g hg =>
    mem_trace_dual_lattice map_polynomial_family_comp b h_loc_15246 hg
  have combine_arithmetic_bounds : ∀ g ∈ L₂, integral_family_condition b g := fun g hg => integral_family_of_mem_closure b (by
    rintro _ ⟨i, rfl⟩ j
    exact ⟨if i = j then 1 else 0, by rw [h_loc_15246]; split_ifs <;> simp⟩) hg
  have h_mem_488 : ∀ g ∈ L₁, integral_family_condition (id : 𝓞 F → 𝓞 F) g := fun g hg =>
    integral_family_of_mem_closure id (by rintro _ ⟨j, rfl⟩; exact h_loc_23009 j) hg
  have hL : L₁ ≤ L₂ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ fun i => h_loc_23009 j (b i))
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hL has_normalized_inverse_data map_polynomial_family_comp rfl rfl
  have hA : Matrix.mulVec ((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).map (algebraMap ℚ F)) ⇑matrix_radius_condition = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← matrix_radius_condition.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr_eq_trace_mul map_polynomial_family_comp (fun j => (b j : F)) h_loc_15246, repr_eq_trace_mul matrix_radius_condition has_normalized_inverse_data h_le_2249,
      mul_comm (has_normalized_inverse_data k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) =
      (map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex,
      Algebra.discr_reindex]
  have eva_108 : Algebra.discr ℚ (fun i => (b i : F)) ≠ 0 := by
    rw [← hbf]
    exact Algebra.discr_not_zero_of_basis ℚ finite_closure_of_mul_sub_mul
  have hD : (map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact eva_108 hdisc
  have hD' : |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have h2 := discriminant_bound_of_house b G h_loc_2879 hG
    rw [hdisc, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at h2
    have h3 : |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| ^ 2 ≤
        ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| ^ 2
          ≤ |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| ^ 2 * |(discr F : ℝ)| :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F *
              (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = ((finrank ℚ F * (2 * G)) ^ finrank ℚ F) ^ 2 := by
            generalize 2 * G = a
            ring
        _ = ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by ring_nf
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h3
  have hrel : L₁.relIndex L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero, Basis.det_apply] at hidx
    exact hD hidx
  have : Finite (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Nat.finite_of_card_ne_zero hrel
  let _ : Fintype (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F)), ?_, ?_, ?_⟩
  · have h1 : (Finset.univ.image
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤
        L₁.relIndex L₂ :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; rfl)
    have h2 : (L₁.relIndex L₂ : ℝ) = |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| := by
      rw [← Basis.det_apply, ← Rat.cast_abs, ← hidx, Rat.cast_natCast]
    calc _ ≤ (L₁.relIndex L₂ : ℝ) := by exact_mod_cast h1
      _ = |((map_polynomial_family_comp.toMatrix has_normalized_inverse_data).det : ℝ)| := h2
      _ ≤ _ := hD'
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact combine_arithmetic_bounds _ (Quotient.out q).2
  · intro g hg
    set q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ := QuotientAddGroup.mk ⟨g, hmem g hg⟩
    refine ⟨((Quotient.out q : ↥L₂) : F), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply h_mem_488
    convert hq using 1
    push_cast
    abel

end w_arith.AllDegreesForm_1
