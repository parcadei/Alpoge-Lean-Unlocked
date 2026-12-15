module
public import P.MvPolynomialReductionCondition_M00728
public import P.FiniteDerivationApply_M59784
public import P.Jump_M35996
public import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds
open w_arith.V.weighted_order_bound.MatrixImplicationChain.ConvexProjectionFamily

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem polynomial_size_bounds_mono_3 (X : AnalyticLocalSection) {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' := by
  have hX' : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => alg_111 h (hX'.size.1 j), fun l => alg_111 h (hX'.size.2.1 l),
      fun i => alg_111 h (hX'.size.2.2 i)⟩⟩

private theorem arithmetic_scale_conditions_mono (X : AnalyticLocalSection) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.ArithmeticScaleConditions g e J) : X.ArithmeticScaleConditions g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have blo_104 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) blo_104
  refine ⟨polynomial_size_bounds_mono_3 X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (alg_111 he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) blo_104

private def section_field (X : AnalyticLocalSection) (hy : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem inverse_coordinate_cramer_formula {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    coordinate_representation_binop A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [coordinate_representation_binop_apply, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem polynomial_size_of_window {G : ℕ → ℕ} (hS : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (E : FinitelyIndexedField) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, Alg_102 h E.y (A c d)) (hx : ∀ c, Alg_102 h E.y (v c x)) :
    Alg_102 (G^[3] h) E.y (coordinate_representation_binop A⁻¹ v b x) := by
  classical
  rw [inverse_coordinate_cramer_formula]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have dif_105 : Alg_102 (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have h_loc_12675 : Alg_102 (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : Alg_102 (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ dif_105 dif_105).2.2.2.1
  have h_loc_19662 : Alg_102 (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    alg_111 (hG.weight_lt_of_boundary_bound (G h)).le h_loc_12675
  exact (hS.1 E (G (G h)) _ _ hinv h_loc_19662).2.1

theorem polynomial_size_principle : polynomial_family_of_lift := by
  intro expansion G G' hL hS hV hD X r g e v J has_independent_restrictions hR wed_100
  classical
  obtain ⟨⟨hκ, hli, log_height_le_of_size_bound⟩, h_loc_19016⟩ := wed_100
  have h_loc_21843 : Num_100 G := hL.1
  have hXs : X.Pol_100 g := hR.1
  have h_loc_24844 : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hXs
  let E : FinitelyIndexedField := section_field X h_loc_24844.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, log_height_le_of_size_bound⟩).1
    have h2 := h_loc_24844.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_loc_16134 : FieldExtensionData.derivation_coordinate_condition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_loc_15349 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    have h_loc_5765 : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [h_loc_15349]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_loc_16134 D h_loc_5765]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_loc_15349, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := exists_nonzero_maximal_minor M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_mem_1466 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_mem_1466, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have h_loc_3475 : ∀ c d, Alg_102 g X.y (A c d) := fun c d => log_height_le_of_size_bound c (f d)
  let v' := coordinate_representation_binop A⁻¹ v
  have h_loc_5183 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [coordinate_representation_binop_apply]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_loc_16179 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, h_loc_5183, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlo_136 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    span_change_of_basis A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have house_zero_2 : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (h_loc_16179 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hlo_136 ▸ Submodule.subset_span ⟨a, rfl⟩
  have hlo_120 : coordinate_representation_binop A v' = v := by
    rw [derivation_matrix_mul, Matrix.mul_nonsing_inv A hA, derivation_matrix_one]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, hlo_136, fun a b => house_zero_2 _ ?_ fun d => ?_, ?_⟩
  · rw [coordinate_representation_binop_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← h_loc_16179 β b, hβ, Derivation.zero_apply]
  · have h3 : Alg_102 (G^[3] g) X.y (v' a (X.T i)) :=
      polynomial_size_of_window hS h_loc_21843 E A v a (X.T i) hr h_loc_3475 fun c => log_height_le_of_size_bound c i
    exact alg_111 (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [hlo_136]
    exact lie_span_closed v h_loc_19016 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, h_loc_5183, h_loc_5183]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ h_loc_24452
    obtain ⟨e₀, he₀, hs⟩ := h_loc_24452
    have hgen := hR.2.2.2
    have h_loc_10555 : ∀ x, Alg_102 (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (alg_111 (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have h_mem_2342 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      h_loc_10555 _ (alg_111 (has_independent_restrictions.trans (h_loc_21843.le_iterate_of_growth 6 e)) (h_loc_3475 c d))
    have h_loc_18477 : Alg_102 (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) h_loc_3475
    have h_le_663 : X.ArithmeticScaleConditions (G g) (G (G g)) J :=
      arithmetic_scale_conditions_mono X (h_loc_21843.weight_lt_of_boundary_bound g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (h_loc_21843.iterate_le_size_add_mul (i := 2) (j := 2) le_rfl has_independent_restrictions) (by norm_num)) hR
    have h_loc_3417 : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 h_le_663 A.det h_loc_18477).1 hA.ne_zero
    have hXe : X.Pol_100 e := polynomial_size_bounds_mono_3 X has_independent_restrictions hXs
    have hme_109 : X.SeparatedBasisData e v := ⟨hκ, hli, fun a i => alg_111 has_independent_restrictions (log_height_le_of_size_bound a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : Alg_102 e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, Alg_102 (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe hme_109).2.1 c x hxe
      have hle : e ≤ G e := (h_loc_21843.weight_lt_of_boundary_bound e).le
      have h3 : Alg_102 (G^[3] (G e)) X.y (v' b x) :=
        polynomial_size_of_window hS h_loc_21843 E A v b x (hr.trans (has_independent_restrictions.trans hle))
          (fun c d => alg_111 (has_independent_restrictions.trans hle) (h_loc_3475 c d)) hvx
      have h4 : e ≤ G^[3] (G e) := h_loc_21843.le_iterate_of_growth 4 e
      have h_mem_2192 := (hS.1 E (G^[3] (G e)) _ _ (alg_111 h4 hxe) (alg_111 h4 hxe)).2.2.2.1
      have h_loc_24669 := alg_111 (h_loc_21843.weight_lt_of_boundary_bound _).le h3
      have abv_100 := (hS.1 E (G (G^[3] (G e))) _ _ h_loc_24669 h_mem_2192).2.1
      rw [div_eq_mul_inv]
      refine h_loc_10555 _ (alg_111 ?_ abv_100)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have height_bihomogeneous_le : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← hlo_120, coordinate_representation_binop_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [AnalyticLocalSection.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.place_val_linear_combination X.z _ _ fun b _ => X.z.A.mul_mem (h_mem_2342 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.residue_congr_mul X.z (h_mem_2342 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.det_mem_and_map_1 X.z A h_mem_2342]
      exact mul_ne_zero he₀ h_loc_3417
    · rw [← Matrix.mulVec_mulVec, ← height_bihomogeneous_le x hx]
      exact hs w x hx hw a

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
