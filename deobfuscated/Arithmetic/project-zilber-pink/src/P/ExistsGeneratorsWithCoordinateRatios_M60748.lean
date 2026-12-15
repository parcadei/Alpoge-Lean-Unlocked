import P.FgAdjoinAndIsTranscendenceBasis_M47458

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.M
open MvPolynomial ArithmeticMatrix.T
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Closed_1 complex_point_set ProjectiveImageCriterion)
open is_admissible_matrix (Over homogeneous_ideal_vanishes_smul spec_stalk_over_iff variable_over_subfield over_bind eval_bind_2 exi_111 exists_bounded_conjugate_fields)
open is_admissible_matrix.C (over_rename_of_injective local_congruence_of_intertwining eval_monomial_eq_coeff_mul ratio_mem_coordinate_field is_algebraic_of_mem_2)
variable {A κ κ' ι ι' : Type} {X W : Set A} {K : Subfield ℂ} {φ : A → κ → ℂ} {ψ : A → ι → ℂ}

theorem integral_mvpoly_mem_range {𝓕 : Set (A → ℂ)} : Closed_1 X 𝓕 W ↔ W ⊆ X ∧ ∀ p ∈ X, (∀ f ∈ 𝓕, (∀ q ∈ W, f q = 0) → f p = 0) → p ∈ W :=
  ⟨fun ⟨_, s, e⟩ => ⟨fun _ h => (e.le h).1, fun _ m h => e.ge ⟨m, fun f a => h f (s a) fun _ w => (e.le w).2 f a⟩⟩,
    fun ⟨s, h⟩ => ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun _ a => a.2 q m⟩)
      fun p m => h p m.1 fun f a b => m.2 f ⟨a, b⟩⟩⟩
theorem over_sum {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∑ i ∈ s, f i) :=
  fun m => by rw [coeff_sum]; exact sum_mem fun i a => h i a m
theorem over_finset_prod {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Over K) (fun _ _ => is_admissible_matrix.Over.mul) (spec_stalk_over_iff.2 ⟨1, map_one _⟩) h
theorem elimination_on_chart_overlap {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {x y : κ → ℂ} : HomogeneousEliminationData x y → (eval y P = 0 ↔ eval x P = 0) := by
  rintro ⟨s, s0, rfl⟩
  rw [homogeneous_ideal_vanishes_smul h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
theorem eval_homogeneous_block {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (j) :
    eval (sum_vanishes_iff_on_uniqueness_sets u v) (rename (·, j) P) = v j ^ n * eval u P := by
  rw [eval_rename, show (sum_vanishes_iff_on_uniqueness_sets u v ∘ (·, j)) = v j • u from funext fun _ => mul_comm _ _, homogeneous_ideal_vanishes_smul h]
theorem eval_renamed_homogeneous_polynomial {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (i) :
    eval (sum_vanishes_iff_on_uniqueness_sets u v) (rename (i, ·) P) = u i ^ n * eval v P := by
  rw [eval_rename, show (sum_vanishes_iff_on_uniqueness_sets u v ∘ (i, ·)) = u i • v from rfl, homogeneous_ideal_vanishes_smul h]
theorem normalize_pair_eq_sum_elim {u : κ → ℂ} {v : ι → ℂ} {i j} (h : sum_vanishes_iff_on_uniqueness_sets u v (i, j) ≠ 0) :
    (fun c => sum_vanishes_iff_on_uniqueness_sets u v (Sum.elim (·, j) (i, ·) c) / sum_vanishes_iff_on_uniqueness_sets u v (i, j)) = Sum.elim ((u i)⁻¹ • u) ((v j)⁻¹ • v) := by
  funext c
  rcases c with c | c
  · exact (mul_div_mul_right _ _ (right_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
  · exact (mul_div_mul_left _ _ (left_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
theorem elimination_of_nonzero_pairing {u u' : κ → ℂ} {v v' : ι → ℂ} (h : HomogeneousEliminationData (sum_vanishes_iff_on_uniqueness_sets u v) (sum_vanishes_iff_on_uniqueness_sets u' v')) (a : sum_vanishes_iff_on_uniqueness_sets u' v' ≠ 0) : HomogeneousEliminationData u u' ∧ HomogeneousEliminationData v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨⟨i, j⟩, a⟩ := Function.ne_iff.1 a
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 a
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne a))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩
theorem bilinear_span_mem (nz : ∀ p ∈ X, φ p ≠ 0 ∧ ψ p ≠ 0) (s : W ⊆ X) (h : ∀ p ∈ X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (∀ Q, Over K Q →
    (∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • φ q) (b • ψ q)) Q = 0) →
      eval (Sum.elim (a • φ p) (b • ψ p)) Q = 0) → p ∈ W) : Closed_1 X (complex_point_set (fun p => sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) K) W :=
  integral_mvpoly_mem_range.2 ⟨s, fun p m z => by
    obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 (coordinate_product_ne_zero (nz p m).1 (nz p m).2)
    refine h p m _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c)) fun Q o w => ?_
    obtain ⟨n, G, g1, g2, lift_compatibility_of_intertwining⟩ := is_admissible_matrix.exists_homogeneous_substitution (over_rename_of_injective o (Sum.elim (·, j) (i, ·))) (i, j)
    have e : ∀ q, sum_vanishes_iff_on_uniqueness_sets (φ q) (ψ q) (i, j) ≠ 0 → (eval (sum_vanishes_iff_on_uniqueness_sets (φ q) (ψ q)) G = 0 ↔
        eval (Sum.elim ((φ q i)⁻¹ • φ q) ((ψ q j)⁻¹ • ψ q)) Q = 0) := fun q c => by
      rw [lift_compatibility_of_intertwining _ c, mul_eq_zero_iff_left (pow_ne_zero _ c), eval_rename, ← normalize_pair_eq_sum_elim c]; rfl
    have := z _ ⟨_, _, (isHomogeneous_X ℂ (i, j)).mul g1, (variable_over_subfield K _).mul g2, rfl⟩ fun q a => by
      simp only [map_mul, eval_X]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => (e q c).2
        (w q a _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c))))
    simp only [map_mul, eval_X] at this
    exact (e p c).1 ((mul_eq_zero.1 this).resolve_left c)⟩
theorem bilinear_mem_of_weight_spaces (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (P : MvPolynomial (κ' × ι') ℂ) (u v) :
    eval (Sum.elim u v) (bind₁ (fun c => rename Sum.inl (F c.1) * rename Sum.inr (G c.2)) P) =
      eval (sum_vanishes_iff_on_uniqueness_sets (fun i => eval u (F i)) fun j => eval v (G j)) P := by
  simp only [eval_bind_2, map_mul, eval_rename]; rfl
theorem homogeneous_relations_change_basis {φ' : A → κ' → ℂ} {ψ' : A → ι' → ℂ} (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (o : ∀ i, Over K (F i))
    (o' : ∀ i, Over K (G i)) (h : ∀ p ∈ X, (φ p ≠ 0 ∧ ψ p ≠ 0) ∧ ∀ a : ℂ, a ≠ 0 → HomogeneousEliminationData (φ' p) (fun i => eval (a • φ p) (F i)) ∧
      HomogeneousEliminationData (ψ' p) fun i => eval (a • ψ p) (G i)) (c : Closed_1 X (complex_point_set (fun p => sum_vanishes_iff_on_uniqueness_sets (φ' p) (ψ' p)) K) W) :
    Closed_1 X (complex_point_set (fun p => sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) K) W := by
  obtain ⟨s, c⟩ := integral_mvpoly_mem_range.1 c
  refine bilinear_span_mem (fun p m => (h p m).1) s fun p m a b a0 exi_122 z => c p m ?_
  rintro _ ⟨n, P, hP, h_loc_7324, rfl⟩ w
  have e := fun q m a b a0 exi_122 => elimination_on_chart_overlap hP (homogeneous_elimination_sum ((h q m).2 a a0).1 ((h q m).2 b exi_122).2)
  exact (e p m a b a0 exi_122).1 ((bilinear_mem_of_weight_spaces F G P _ _).symm.trans (z _ (over_bind h_loc_7324 _ fun c => (over_rename_of_injective (o _) _).mul
    (over_rename_of_injective (o' _) _)) fun q u a b a0 exi_122 => (bilinear_mem_of_weight_spaces F G P _ _).trans ((e q (s u) a b a0 exi_122).2 (w q u))))
theorem homogeneous_elimination_of_nonzero_smul (u : κ → ℂ) {a : ℂ} (h : a ≠ 0) : HomogeneousEliminationData u fun i => eval (a • u) (.X i) := ⟨a, h, funext fun _ => eval_X _⟩

theorem exists_generators_with_coordinate_ratios : segment_estimate_of_transverse_separation := fun A A' κ κ' _ _ X X' θ θ' 𝒯 h_arg_14064 m m' => by
  classical
  refine ⟨⟨((𝒯 ×ˢ h_arg_14064) ×ˢ Finset.univ).image fun t : _ × κ × κ' => insert t.2.1 t.1.1 ×ˢ insert t.2.2 t.1.2,
    fun p h => coordinate_product_ne_zero (m.ne _ h.1) (m'.ne _ h.2), fun p h => ?_, fun x _ ⟨_, t, t0⟩ z => ?_⟩, fun K W s => ⟨fun c => ?_, fun ⟨𝓡, o, h⟩ =>
      bilinear_span_mem (fun p h => ⟨m.ne _ h.1, m'.ne _ h.2⟩) s fun p u a b a0 exi_122 z => (h _ u.1 _ u.2 a b a0 exi_122).1 fun f v =>
        z f (o f v) fun q w a b a0 exi_122 => (h _ (s w).1 _ (s w).2 a b a0 exi_122).2 w f v⟩⟩
  · obtain ⟨T, t, t0⟩ := m.exists_bounded_eliminant_of_invariant_family _ h.1
    obtain ⟨T', t', t1⟩ := m'.exists_bounded_eliminant_of_invariant_family _ h.2
    obtain ⟨i, a⟩ := Function.ne_iff.1 (m.ne _ h.1)
    obtain ⟨j, b⟩ := Function.ne_iff.1 (m'.ne _ h.2)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ((T, T'), i, j)) (by simp [t, t']), Finset.prod_ne_zero_iff.2 fun c u => ?_⟩
    obtain ⟨u, v⟩ := Finset.mem_product.1 u
    exact mul_ne_zero ((Finset.mem_insert.1 u).elim (fun e => e ▸ a) (Finset.prod_ne_zero_iff.1 t0 _))
      ((Finset.mem_insert.1 v).elim (fun e => e ▸ b) (Finset.prod_ne_zero_iff.1 t1 _))
  · obtain ⟨⟨⟨T, T'⟩, i, j⟩, u, rfl⟩ := Finset.mem_image.1 t
    obtain ⟨u, v⟩ := Finset.mem_product.1 (Finset.mem_product.1 u).1
    replace t0 := fun a b c d => Finset.prod_ne_zero_iff.1 t0 (a, b) (Finset.mem_product.2 ⟨c, d⟩)
    have c := t0 i j (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    obtain ⟨p, hp, a⟩ := m.image (fun k => x (k, j)) (Function.ne_iff.2 ⟨i, c⟩) ⟨T, u, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 k j (Finset.mem_insert_of_mem w) (Finset.mem_insert_self _ _)⟩ fun n P hP w => (eval_rename (·, j) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (eval_homogeneous_block hP _ _ j).trans (mul_eq_zero_of_right _ (w _ y.1)))
    obtain ⟨p', hp', b⟩ := m'.image (fun k => x (i, k)) (Function.ne_iff.2 ⟨j, c⟩) ⟨T', v, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 i k (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w)⟩ fun n P hP w => (eval_rename (i, ·) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (eval_renamed_homogeneous_polynomial hP _ _ i).trans (mul_eq_zero_of_right _ (w _ y.2)))
    refine ⟨(p, p'), ⟨hp, hp'⟩, is_admissible_matrix.C.div_eq_of_homogeneous_elimination_1 (homogeneous_elimination_sum a b) (is_admissible_matrix.C.polarization_symm ⟨_, c, funext fun k => ?_⟩)⟩
    have := z _ _ (((isHomogeneous_X ℂ (k.1, j)).mul (isHomogeneous_X ℂ (i, k.2))).sub
      ((isHomogeneous_X ℂ (i, j)).mul (isHomogeneous_X ℂ k))) fun q _ => by simp only [map_sub, map_mul, eval_X]; ring
    simp only [map_sub, map_mul, eval_X, sub_eq_zero] at this
    exact this
  · refine ⟨{Q | Over K Q ∧ ∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • θ q.1) (b • θ' q.2)) Q = 0}, fun _ h => h.1,
      fun p u p' v a b a0 exi_122 => ⟨fun z => (integral_mvpoly_mem_range.1 c).2 _ ⟨u, v⟩ ?_, fun w f h => h.2 _ w a b a0 exi_122⟩⟩
    rintro _ ⟨n, P, hP, h_loc_7324, rfl⟩ w
    have e := fun (q : A × A') a b a0 exi_122 => elimination_on_chart_overlap hP (homogeneous_elimination_sum (homogeneous_elimination_of_nonzero_smul (θ q.1) (a := a) a0) (homogeneous_elimination_of_nonzero_smul (θ' q.2) (a := b) exi_122))
    exact (e (p, p') a b a0 exi_122).1 ((bilinear_mem_of_weight_spaces .X .X P _ _).symm.trans (z _ ⟨over_bind h_loc_7324 _ fun c => (over_rename_of_injective (variable_over_subfield _ _) _).mul
      (over_rename_of_injective (variable_over_subfield _ _) _), fun q u a b a0 exi_122 => (bilinear_mem_of_weight_spaces .X .X P _ _).trans ((e q a b a0 exi_122).2 (w q u))⟩))

theorem projective_dimension_add_bound [Fintype κ] [Fintype ι] (hR : is_admissible_matrix.weierstrass_rational_function_3) {x : κ → ℂ} {y : ι → ℂ} (x0 : x ≠ 0) (frame_residual : y ≠ 0) :
    exi_111 K (sum_vanishes_iff_on_uniqueness_sets x y) = exi_111 K y + exi_111 (exists_bounded_conjugate_fields K y) x := by
  have z0 := coordinate_product_ne_zero x0 frame_residual
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  obtain ⟨j, b⟩ := Function.ne_iff.1 frame_residual
  obtain ⟨-, e1, e2, -⟩ := hR _ _ K _ _ z0 frame_residual
  replace e2 := e2.1 fun c₀ c => is_algebraic_of_mem_2 ((mul_div_mul_left _ _ a).subst (motive := (· ∈ _)) (ratio_mem_coordinate_field K (sum_vanishes_iff_on_uniqueness_sets x y) (i, c₀) (i, c)))
  have spe_100 := is_admissible_matrix.rank_le_of_algebraic_relation hR (K := exists_bounded_conjugate_fields K y) x0 z0 fun c₀ c => is_algebraic_of_mem_2 (coordinate_ratio_mem (fun _ _ => ratio_mem_coordinate_field _ _ _ _)
    (fun _ _ => (le_sup_left : exists_bounded_conjugate_fields K y ≤ _) (ratio_mem_coordinate_field _ _ _ _)) c c₀)
  have finite_prime_condition_of_max_valuation_diff := is_admissible_matrix.rank_le_of_algebraic_relation hR (K := exists_bounded_conjugate_fields K y) z0 x0 fun c₀ c =>
    is_algebraic_of_mem_2 ((mul_div_mul_right _ _ b).subst (motive := (· ∈ _)) (ratio_mem_coordinate_field _ (sum_vanishes_iff_on_uniqueness_sets x y) (c₀, j) (c, j)))
  omega
theorem den {v : ι → ℂ} {a : ℂ} (a0 : a ≠ 0) {P : MvPolynomial κ ℂ} (o : Over (exists_bounded_conjugate_fields K v) P) :
    ∃ R, Over K R ∧ ∀ u, eval (Sum.elim u (a • v)) R = 0 ↔ eval u P = 0 := by
  classical
  let S := ((eval (a • v)).comp (map K.subtype)).range
  have le : exists_bounded_conjugate_fields K v ≤ Subfield.closure S := sup_le (fun t h => Subfield.subset_closure ⟨C ⟨t, h⟩, by simp⟩)
    (Subfield.closure_le.2 (by
      rintro _ ⟨c₀, c, rfl⟩
      rw [← mul_div_mul_left _ _ a0]
      exact div_mem (Subfield.subset_closure ⟨.X c, by simp⟩) (Subfield.subset_closure ⟨.X c₀, by simp⟩)))
  have : ∀ m, ∃ b ∈ S, b ≠ 0 ∧ b * P.coeff m ∈ S := fun m => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (le (o m))
    rw [Subring.closure_eq] at hy hz
    by_cases h : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← e, h, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h, by rwa [← e, mul_div_cancel₀ _ h]⟩
  choose b evr_100 exi_122 blm_100 using this
  have : ∀ m ∈ P.support, (∏ n ∈ P.support, b n) * P.coeff m ∈ S := fun m h => by
    rw [← Finset.prod_erase_mul _ _ h, mul_assoc]
    exact mul_mem (prod_mem fun n _ => evr_100 n) (blm_100 m)
  choose! q hq using this
  refine ⟨∑ m ∈ P.support, rename Sum.inr (map K.subtype (q m)) * rename Sum.inl (monomial m 1), over_sum fun m _ =>
    (over_rename_of_injective (spec_stalk_over_iff.2 ⟨_, rfl⟩) _).mul (over_rename_of_injective (is_admissible_matrix.C.over_mono K m) _), fun u => ?_⟩
  rw [← mul_eq_zero_iff_left (b := eval u P) (Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ P.support) => exi_122 n), eval_eq_sum_coeff_mul_monomial_1 u, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun m h => ?_]
  rw [map_mul, eval_rename, eval_rename, eval_monomial_eq_coeff_mul, one_mul, ← mul_assoc, ← hq m h]; rfl
theorem homogeneous_evaluation_descent {p q : A} (h : q ∈ SiegelGeometry.F.exists_column_choice_for_det_product X (fun p => sum_vanishes_iff_on_uniqueness_sets (φ p) (ψ p)) K p) (e : ψ q = ψ p) (z : sum_vanishes_iff_on_uniqueness_sets (φ q) (ψ q) ≠ 0)
    {P : MvPolynomial κ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (o : Over (exists_bounded_conjugate_fields K (ψ p)) P) (w : eval (φ p) P = 0) : eval (φ q) P = 0 := by
  obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 z
  have c' := (is_admissible_matrix.C.frame_vanishing_transfer h c).1
  obtain ⟨R, h_loc_2138, projection_relations_vanish⟩ := den (inv_ne_zero (right_ne_zero_of_mul c')) o
  have := is_admissible_matrix.C.theta_polynomial_vanishing_transfer h c (Sum.elim (·, j) (i, ·)) h_loc_2138 (by
    rw [normalize_pair_eq_sum_elim c', projection_relations_vanish, homogeneous_ideal_vanishes_smul hP, w, mul_zero])
  rwa [normalize_pair_eq_sum_elim c, e, projection_relations_vanish, elimination_on_chart_overlap hP ⟨_, inv_ne_zero (left_ne_zero_of_mul c), rfl⟩] at this
end ArithmeticMatrix.M
