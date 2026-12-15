import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M05246
import P.ExistsFiniteFiberOffExceptionalSet_M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Matrix

namespace X

variable {L : Type} [Field L]

lemma abs_det_le_factorial_mul_prod_1 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ algebraic_relation_of_cofinite_specializations v (Fintype.card ι).factorial * ∏ i, exists_fixed_tripotent_of_idempotent v M i :=
  absolute_value_det_le_factorial_mul v M _ (Finset.prod_nonneg fun i _ => nonneg_of_subadditive_homogeneous v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => abs_entry_le_row_bound v M i (σ i)))

lemma factorial_value_pos (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < algebraic_relation_of_cofinite_specializations v n.factorial :=
  lt_of_lt_of_le one_pos (one_le_specialization_bound v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma abs_factorial_le_factorial (v : AbsoluteValue L ℝ) (n : ℕ) :
    algebraic_relation_of_cofinite_specializations v n.factorial ≤ n.factorial := by
  by_cases wed_100 : IsNonarchimedean ⇑v
  · rw [nonarchimedean_factor_eq_one wed_100]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [archimedean_factor_eq_nat wed_100]

lemma log_factorial_le_matrix_abs {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (algebraic_relation_of_cofinite_specializations v (Fintype.card ι).factorial) ≤ matrix_abs_value v M := by
  have hP : 0 < ∏ i, exists_fixed_tripotent_of_idempotent v M i := Finset.prod_pos fun i _ => matrix_row_bound_pos_of_det_ne_zero v M hM i
  have hc := factorial_value_pos v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (abs_det_le_factorial_mul_prod_1 v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (matrix_row_bound_pos_of_det_ne_zero v M hM i).ne')] at h
  unfold matrix_abs_value
  linarith

lemma neg_log_factorial_le_matrix_height {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ matrix_abs_value v M :=
  le_trans (neg_le_neg (Real.log_le_log (factorial_value_pos v _) (abs_factorial_le_factorial v _)))
    (log_factorial_le_matrix_abs v M hM)

lemma matrix_height_nonneg_of_nonarchimedean {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (wed_100 : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ matrix_abs_value v M := by
  have h := log_factorial_le_matrix_abs v M hM
  rwa [nonarchimedean_factor_eq_one wed_100, Real.log_one, neg_zero] at h

lemma exists_independent_subset_rank_bound {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, commuting_matrix_polynomial_relation, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← commuting_matrix_polynomial_relation]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem determinant_comparison_of_injective_map {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (submodule_integrality : M * S = diagonal la * (M * T)) (h_loc_15859 : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (h_exists_168 : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ matrix_abs_value v M + matrix_abs_value v M' + 2 * Real.log (mem_level_three_of_related v r) := by
  classical
  have hcf := factorial_value_pos v r
  have h_le_4928 : algebraic_relation_of_cofinite_specializations v r.factorial ≤ mem_level_three_of_related v r := by
    rw [factorial_power_bound]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (one_le_specialization_bound v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := h_exists_168 ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have level_ne_one := Real.log_le_log ha h1
    rw [Real.log_one] at level_ne_one
    have exc_100 := Real.log_nonneg h2
    have hD := log_factorial_le_matrix_abs v M hM
    have hD' := log_factorial_le_matrix_abs v M' hM'
    have hk := Real.log_le_log hcf h_le_4928
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have h_linIndep_51 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have h_loc_5812 : r' ≤ r := by simpa using h_linIndep_51.fintype_card_le_finrank
    have h_ne_zero_358 : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, blo_104, h_mem_999⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have h_loc_702 : i ∉ J := fun h => by simpa using blo_104 h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem h_loc_702, h_mem_999]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert h_loc_702, hi, map_zero, zero_mul] at h
      linarith
    have h_linIndep_6 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← submodule_integrality, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (h_ne_zero_358 i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := NumberFieldPolynomials_1.log_product_ratio_le_matrix_bound v M M' S T hM hM' h_linIndep_6 h_linIndep_51 la la'
      (by rw [Matrix.mul_assoc]; exact submodule_integrality) (by rw [Matrix.mul_assoc]; exact h_loc_15859) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact h_exists_168)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem sum_finite_place_le_height {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.matrix_abs_value w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.matrix_abs_value v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set affine_lie_morphism_of_torsion_fixed : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with h_arg_8116
  have height_matrix_bound_of_local_estimates : 0 ≤ affine_lie_morphism_of_torsion_fixed := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have height_bihomogeneous_le : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have h_loc_4149 : ∀ w ∉ E, ∀ i, X.exists_fixed_tripotent_of_idempotent w.1 M i = 1 := by
    intro w hw i
    obtain ⟨analytic_at_of_local_condition, hlo_200⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (height_bihomogeneous_le i)
    have : Nonempty ι := ⟨analytic_at_of_local_condition⟩
    have bounded_field_representation_one : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (bounded_field_representation_one l hl).le
    · exact (bounded_field_representation_one analytic_at_of_local_condition hlo_200).symm.le.trans (X.abs_entry_le_row_bound w.1 M i analytic_at_of_local_condition)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.exists_fixed_tripotent_of_idempotent v.1 M i) +
        ∑ w ∈ T, Real.log (X.exists_fixed_tripotent_of_idempotent w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (height_bihomogeneous_le i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra h_mem_1890
      exact hw (h_loc_4149 w (fun h => h_mem_1890 (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.matrix_row_bound_pos_of_det_ne_zero v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.matrix_row_bound_pos_of_det_ne_zero w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.matrix_abs_value v.1 M + ∑ w ∈ T, X.matrix_abs_value w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.exists_fixed_tripotent_of_idempotent v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.exists_fixed_tripotent_of_idempotent v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.exists_fixed_tripotent_of_idempotent w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.exists_fixed_tripotent_of_idempotent w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.exists_fixed_tripotent_of_idempotent v.1 M i) +
            ∑ w ∈ T, Real.log (X.exists_fixed_tripotent_of_idempotent w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.exists_fixed_tripotent_of_idempotent v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.exists_fixed_tripotent_of_idempotent w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.matrix_abs_value, mul_sub, Finset.sum_sub_distrib]
          linarith
  have h_loc_23468 : ∀ w : FinitePlace L, 0 ≤ X.matrix_abs_value w.1 M := fun w =>
    X.matrix_height_nonneg_of_nonarchimedean (fun x y => FinitePlace.add_le w x y) M hM
  have h_loc_12519 : ∀ v : InfinitePlace L, -affine_lie_morphism_of_torsion_fixed ≤ X.matrix_abs_value v.1 M := fun v =>
    X.neg_log_factorial_le_matrix_height v.1 M hM
  have h_loc_438 : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hei_109 : -(Module.finrank ℚ L * affine_lie_morphism_of_torsion_fixed) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.matrix_abs_value v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-affine_lie_morphism_of_torsion_fixed) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.matrix_abs_value v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_loc_12519 v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_loc_438] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.matrix_abs_value w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.matrix_abs_value w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => h_loc_23468 w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have adj_101 : 0 ≤ ∑ w ∈ hE.toFinset, X.matrix_abs_value w.1 M := Finset.sum_nonneg fun w _ => h_loc_23468 w
    have height_cons_one_le_sum : (v0.mult : ℝ) * (X.matrix_abs_value v0.1 M + affine_lie_morphism_of_torsion_fixed) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.matrix_abs_value v.1 M + affine_lie_morphism_of_torsion_fixed) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.matrix_abs_value v.1 M + affine_lie_morphism_of_torsion_fixed))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [h_loc_12519 v])) (Finset.mem_univ v0)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.matrix_abs_value v.1 M + affine_lie_morphism_of_torsion_fixed) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.matrix_abs_value v.1 M + Module.finrank ℚ L * affine_lie_morphism_of_torsion_fixed := by
      rw [← h_loc_438, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.matrix_abs_value v0.1 M + affine_lie_morphism_of_torsion_fixed := by linarith [h_loc_12519 v0]
    have h3 : X.matrix_abs_value v0.1 M + affine_lie_morphism_of_torsion_fixed ≤ (v0.mult : ℝ) * (X.matrix_abs_value v0.1 M + affine_lie_morphism_of_torsion_fixed) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem spanning_family_vanishing_criterion {L WittCoordinateLift ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (WittCoordinateLift → L))
    (g : ι → WittCoordinateLift → L) (Z Z' : Finset WittCoordinateLift) (h_le_4700 : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (h_loc_13196 : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (exi_111 V Z) ↪ WittCoordinateLift) (c : Fin (exi_111 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : WittCoordinateLift → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (exi_111 V Z)), I.card = exi_111 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (exi_111 V Z)), I.card = exi_111 V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.matrix_abs_value v (Matrix.of fun i l => g (c l) (z i)) +
            X.matrix_abs_value v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.mem_level_three_of_related v (exi_111 V Z)) := by
  classical
  set h_loc_2979 : (WittCoordinateLift → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → WittCoordinateLift) with h_linIndep_9
  have h_loc_15911 : ∀ (φ : WittCoordinateLift → L) (x : Z), h_loc_2979 φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have exi_115 : ∀ (d : Fin (exi_111 V Z) → L) (c : Fin (exi_111 V Z) → ι) (p : WittCoordinateLift),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, h_linIndep_40, h_arg_4866⟩ := X.exists_independent_subset_rank_bound (V.map h_loc_2979) (fun a => h_loc_2979 (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (exi_111 V Z) rfl
  have h_loc_18213 : ∀ φ ∈ V, ∃ d : Fin (exi_111 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : h_loc_2979 φ ∈ Submodule.span L (Set.range ((fun a => h_loc_2979 (g a)) ∘ c)) := by
      rw [h_arg_4866]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have h_diff : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, h_loc_15911, smul_eq_mul] at h1
      rw [Pi.sub_apply, exi_115, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have h_loc_8269 := (h_loc_13196 _ hψ).mp h_diff
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (h_diff p) (h_loc_8269 p)
    rw [Pi.sub_apply, exi_115, sub_eq_zero] at h0
    exact h0
  have h_loc_15235 : ∀ d : Fin (exi_111 V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp h_linIndep_40) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [h_loc_15911, mul_comm] using hd x)
    funext l
    exact h l
  have h_loc_14018 : ∀ d : Fin (exi_111 V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply h_loc_15235
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (h_loc_13196 _ hψ).mpr (fun z hz => (exi_115 d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (exi_115 d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426, dif_105⟩ :=
    X.exists_of_independent_powers_and_det (fun (x : Z) (l : Fin (exi_111 V Z)) => g (c l) x.1) h_loc_15235
  obtain ⟨h_arg_9292, h_arg_8691, hdet'⟩ :=
    X.exists_of_independent_powers_and_det (fun (x : Z') (l : Fin (exi_111 V Z)) => g (c l) x.1) h_loc_14018
  let z : Fin (exi_111 V Z) ↪ WittCoordinateLift := ⟨fun i => (adjoint_conjugate_bracket_coordinates i).1, Subtype.val_injective.comp h_loc_20426⟩
  let z' : Fin (exi_111 V Z) ↪ WittCoordinateLift := ⟨fun i => (h_arg_9292 i).1, Subtype.val_injective.comp h_arg_8691⟩
  obtain ⟨σ, h_linIndep_4, -⟩ := X.exists_independent_subset_rank_bound (V'.map h_loc_2979) (fun φ : V' => h_loc_2979 φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (exi_111 V' Z) rfl
  refine ⟨z, z', c, fun i => (adjoint_conjugate_bracket_coordinates i).2, fun i => (h_arg_9292 i).2, dif_105, hdet', ?_⟩
  intro v s t a a' hst ht ha hla h_exists_168
  have hS : ∀ b : Fin (exi_111 V' Z), ∃ d : Fin (exi_111 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => h_loc_18213 _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (exi_111 V' Z), ∃ d : Fin (exi_111 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => h_loc_18213 _ (hst _ (σ b).2).2
  choose weighted_characteristic_integral h_mem_842 using hS
  choose polynomial_bound_transform h_loc_24193 using hT
  let WeightedIrreducibilityBounds : Matrix (Fin (exi_111 V Z)) (Fin (exi_111 V' Z)) L := Matrix.of fun l b => weighted_characteristic_integral b l
  let IsTerm : Matrix (Fin (exi_111 V Z)) (Fin (exi_111 V' Z)) L := Matrix.of fun l b => polynomial_bound_transform b l
  have h_loc_576 : ∀ (w : Fin (exi_111 V Z) → WittCoordinateLift), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * WeightedIrreducibilityBounds) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * IsTerm) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (h_mem_842 b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (h_loc_24193 b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (exi_111 V Z) → WittCoordinateLift), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * WeightedIrreducibilityBounds = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * IsTerm) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (h_loc_576 w hw i b).1, (h_loc_576 w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have h_inj_39 : ∀ d, IsTerm.mulVec d = 0 → d = 0 := by
    intro d hd
    have h_mem_662 : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have h_lt_119 : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * IsTerm).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * IsTerm).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(h_loc_576 z (fun i => Or.inl (adjoint_conjugate_bracket_coordinates i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := h_loc_18213 _ (h_le_4700 h_mem_662)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero dif_105
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (adjoint_conjugate_bracket_coordinates i).1 (Or.inl (adjoint_conjugate_bracket_coordinates i).2)).symm.trans (h_lt_119 i)
    have h_loc_14229 : h_loc_2979 (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [h_loc_15911, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp h_linIndep_4) d (by
      refine Eq.trans ?_ h_loc_14229
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.determinant_comparison_of_injective_map v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) WeightedIrreducibilityBounds IsTerm
    _ _ a a' dif_105 hdet' h_inj_39 (hdiag z (fun i => Or.inl (adjoint_conjugate_bracket_coordinates i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (h_arg_9292 i).2) (fun i => (ht i).2)) ha hla h_exists_168

end NumberFieldPolynomials_1
