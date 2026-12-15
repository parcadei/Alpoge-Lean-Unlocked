import P.ExistsNonzeroMinorAndLargerVanish_M48180
import P.WeightedIrreducibilityBounds_M89907
import P.MulHeightAlgebraMapEqPowFinrank_M97642
import P.WittCoordinateLift_M17593
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.X
open MvPolynomial Module Finset
open NumberField Height AlgebraicCoordinates_1.K
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem height_comp_embedding_eq_normalized_log_height {L : Type} [Field L] [NumberField L] (j : L →+* base_field) (x : ι → L) : norm_kernel_descent (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := NumberFieldPolynomials_1.M.free_graded_generators _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [norm_kernel_descent, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem exists_common_number_field_lift (x : ι → base_field) (y : κ → base_field) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* base_field)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, exists_extension_matrix_data _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem norm_kernel_descent_nonneg (x : ι → base_field) : 0 ≤ norm_kernel_descent x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem norm_kernel_mul_le (x y : ι → base_field) : norm_kernel_descent (x * y) ≤ norm_kernel_descent x + norm_kernel_descent y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := exists_common_number_field_lift x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, height_comp_embedding_eq_normalized_log_height, height_comp_embedding_eq_normalized_log_height, height_comp_embedding_eq_normalized_log_height, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem kernel_norm_comp_le (f : κ → ι) (x : ι → base_field) : norm_kernel_descent (x ∘ f) ≤ norm_kernel_descent x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := exists_common_number_field_lift x x
  rw [Function.comp_assoc, height_comp_embedding_eq_normalized_log_height, height_comp_embedding_eq_normalized_log_height]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem norm_kernel_smul (x : ι → base_field) {c : base_field} (h : c ≠ 0) : norm_kernel_descent (c • x) = norm_kernel_descent x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := exists_common_number_field_lift x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, height_comp_embedding_eq_normalized_log_height, height_comp_embedding_eq_normalized_log_height,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem monomial_norm_bound (y : κ → base_field) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    norm_kernel_descent (fun i => eval y (monomial (α i) 1)) ≤ a * norm_kernel_descent y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := exists_common_number_field_lift y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], height_comp_embedding_eq_normalized_log_height, height_comp_embedding_eq_normalized_log_height, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (log_height_monomials_le_1 y a α h) (Nat.cast_nonneg _)
theorem height_eq_normalized_log_height_1 {L : Type} [Field L] [NumberField L] (j : L →+* base_field) (u : L) : ad_action_eq_commutator (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← height_comp_embedding_eq_normalized_log_height j, ad_action_eq_commutator]
  congr 1
  funext i
  fin_cases i <;> simp
theorem commutator_action_pow (u : base_field) (m : ℕ) : ad_action_eq_commutator (u ^ m) = m * ad_action_eq_commutator u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := exists_common_number_field_lift (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, height_eq_normalized_log_height_1, height_eq_normalized_log_height_1, logHeight₁_pow, mul_div_assoc]
theorem coordinate_complexity_le_tuple (a : Fin N → base_field) (l) : ad_action_eq_commutator (a l) ≤ computable_triple_fst a :=
  le_of_eq_of_le (congrArg norm_kernel_descent (funext fun i => by fin_cases i <;> rfl)) (kernel_norm_comp_le ![l.succ, 0] (rational_matrix_bound_base a))
theorem triple_fst_le_card_mul (a : Fin N → base_field) {H : ℝ} (h : ∀ l, ad_action_eq_commutator (a l) ≤ H) : computable_triple_fst a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), norm_kernel_descent (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using monomial_norm_bound (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (norm_kernel_mul_le _ _).trans (add_le_add ((kernel_norm_comp_le _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg norm_kernel_descent (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : base_field)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [rational_matrix_bound_base, (Fin.succ_ne_zero _).symm]
theorem number_field_scalar_condition : cubic_relation_height_bound := by
  refine ⟨fun L ι _ _ _ => height_comp_embedding_eq_normalized_log_height, fun N a => ⟨norm_kernel_descent_nonneg _, coordinate_complexity_le_tuple a, fun _ => triple_fst_le_card_mul a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : base_field, ad_action_eq_commutator (a - b + c) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b + ad_action_eq_commutator c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := exists_common_number_field_lift ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, height_eq_normalized_log_height_1, height_eq_normalized_log_height_1, height_eq_normalized_log_height_1, height_eq_normalized_log_height_1, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (height_eq_normalized_log_height_1 (Rat.castHom base_field) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev IntegralFieldRealization (N : ℕ) := (Fin N → base_field) × (Fin N → base_field)
def exists_partial_specialization_lift : BinaryPolynomial_1 N →ₐ[base_field] IntegralFieldRealization N → base_field := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def auxiliary_coefficient_polynomial (N p q : ℕ) : Submodule base_field (BinaryPolynomial_1 N) := Submodule.span base_field
  {G | ∃ A B : scaled_corrections_mem_valuation_subring N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev SubmoduleExpr (N p q : ℕ) : Submodule base_field (IntegralFieldRealization N → base_field) := (auxiliary_coefficient_polynomial N p q).map exists_partial_specialization_lift.toLinearMap
variable {p q p' q' : ℕ}
theorem transform_le_transform_iff (h : p ≤ p') (h' : q ≤ q') : auxiliary_coefficient_polynomial N p q ≤ auxiliary_coefficient_polynomial N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem auxiliary_total_degree_le {G} (h : G ∈ auxiliary_coefficient_polynomial N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional base_field (auxiliary_coefficient_polynomial N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (auxiliary_total_degree_le h)
theorem submodule_expr_mul {φ ψ} (h : φ ∈ SubmoduleExpr N p q) (h' : ψ ∈ SubmoduleExpr N p' q') : φ * ψ ∈ SubmoduleExpr N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ auxiliary_coefficient_polynomial N _ _) (Submodule.mul_mem_mul h h'), map_mul exists_partial_specialization_lift _ _⟩
  rw [auxiliary_coefficient_polynomial, auxiliary_coefficient_polynomial, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem eval_mul_eval_mem_submodule {A B : scaled_corrections_mem_valuation_subring N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ SubmoduleExpr N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [exists_partial_specialization_lift, eval_rename, Function.comp_def]⟩
theorem pow_mem_submodule_expr {φ} (h : φ ∈ SubmoduleExpr N p q) (e : ℕ) : φ ^ e ∈ SubmoduleExpr N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using eval_mul_eval_mem_submodule (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact submodule_expr_mul ih h

theorem specialized_total_degree_le {G : EmbeddingParameters base_field N} (h : G.IsHomogeneous p) : (aeval (rational_matrix_bound_base X) G : scaled_corrections_mem_valuation_subring N).totalDegree ≤ p := by
  rw [block_mem_hom_iff h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (MonomialPhaseOperator.finrank_adjoin_le_card_of_galois_labels.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [rational_matrix_bound_base]
theorem eval_scaled_correction (x : Fin N → base_field) (G : EmbeddingParameters base_field N) : eval x (aeval (rational_matrix_bound_base X) G : scaled_corrections_mem_valuation_subring N) = eval (rational_matrix_bound_base x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem exists_bounded_polynomial_correction (Φ : E291425.DifferentialLieComparison base_field N) (a b : ℕ) (h : a = 0 ∨ combine_algebra_blocks N Φ.d ≤ b) :
    ∃ g : MonomialPhaseOperator (Fin (N + 1)) a × MonomialPhaseOperator (Fin (N + 1)) b → scaled_corrections_mem_valuation_subring N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : scaled_corrections_mem_valuation_subring N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span base_field (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → norm_kernel_descent (fun i => eval x (g i)) ≤ a * computable_triple_fst (arithmeticAction_1 Φ x) + b * computable_triple_fst x := by
  let Ψ : DifferentialLieComparison base_field N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.linear_apply_ne_zero c (funext h)⟩
  have sp := span_generators_eq_homogeneous Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (rational_matrix_bound_base X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact specialized_total_degree_le (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := E291425.exists_homogeneous_extension_1 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (rational_matrix_bound_base X) : _ →ₐ[base_field] scaled_corrections_mem_valuation_subring N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show rational_matrix_bound_base X ∘ Fin.succ = (X : _ → scaled_corrections_mem_valuation_subring N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.arithmeticAction_1 (rational_matrix_bound_base x) = den Φ x • rational_matrix_bound_base (arithmeticAction_1 Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [eval_scaled_correction, eval_graph_generator]
    refine (norm_kernel_mul_le _ _).trans (add_le_add ((monomial_norm_bound _ _ _ fun i : _ × _ => MonomialPhaseOperator.finrank_adjoin_le_card_of_galois_labels.1 i.1.2).trans_eq ?_)
      (monomial_norm_bound _ _ _ fun i : _ × _ => MonomialPhaseOperator.finrank_adjoin_le_card_of_galois_labels.1 i.2.2))
    rw [e1, norm_kernel_smul _ hx, computable_triple_fst]

theorem exists_complementary_rank_minor (Φ Φ' : E291425.DifferentialLieComparison base_field N) (a b a' b' : ℕ) (h : a = 0 ∨ combine_algebra_blocks N Φ.d ≤ b) (h' : a' = 0 ∨ combine_algebra_blocks N Φ'.d ≤ b') :
    ∃ g : (MonomialPhaseOperator (Fin (N + 1)) a × MonomialPhaseOperator (Fin (N + 1)) b) × MonomialPhaseOperator (Fin (N + 1)) a' × MonomialPhaseOperator (Fin (N + 1)) b' → IntegralFieldRealization N → base_field,
      Submodule.span base_field (Set.range g) = SubmoduleExpr N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : IntegralFieldRealization N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        norm_kernel_descent (fun i => g i z) ≤ a * computable_triple_fst (arithmeticAction_1 Φ z.1) + b * computable_triple_fst z.1 + (a' * computable_triple_fst (arithmeticAction_1 Φ' z.2) + b' * computable_triple_fst z.2) := by
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := exists_bounded_polynomial_correction Φ a b h
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_bounded_polynomial_correction Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (norm_kernel_mul_le _ _).trans (add_le_add ((kernel_norm_comp_le Prod.fst _).trans (lift_compatibility_of_intertwining _ x)) ((kernel_norm_comp_le Prod.snd _).trans (map_ring_bifiltration_exp_mul_exp _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact eval_mul_eval_mem_submodule (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [exists_partial_specialization_lift, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra base_field Ω] {ξ η : Fin N → Ω}
def EncodingSizeBounds (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (IntegralFieldRealization N)) : Prop :=
  ∀ G ∈ auxiliary_coefficient_polynomial N p q, (∀ z ∈ Z, exists_partial_specialization_lift G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem EncodingSizeBounds.le {Z} (h : EncodingSizeBounds ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : EncodingSizeBounds ξ η p q Z := fun G g => h G (transform_le_transform_iff a b g)
theorem EncodingSizeBounds.sta_101 {Z Z'} (h : EncodingSizeBounds ξ η p q Z) (h' : EncodingSizeBounds ξ η p q Z') : ∀ φ ∈ SubmoduleExpr N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem exists_bounded_nonvanishing_specializations {k : ℕ} {P} (h : coordinate_pair_predicate_condition ξ η k P) {Q : BinaryPolynomial_1 N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, EncodingSizeBounds ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ exists_partial_specialization_lift Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := exists_finite_vanishing_test (auxiliary_coefficient_polynomial N p q) exists_partial_specialization_lift.toLinearMap
    {z | (P z.1 z.2 ∧ exists_partial_specialization_lift Q z ≠ 0) ∧ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, spe_100⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (auxiliary_total_degree_le g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at spe_100
  exact spe_100.1 (b G g c (x, y) ⟨⟨e1, spe_100.2⟩, e2⟩)
theorem EncodingSizeBounds.exi_111 {Z} (h : EncodingSizeBounds ξ η p q Z) : NumberFieldPolynomials_1.exi_111 (SubmoduleExpr N p q) Z = finrank base_field (PolarizedPeriodData base_field ξ η p q) := by
  have e : PolarizedPeriodData base_field ξ η p q = (auxiliary_coefficient_polynomial N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [auxiliary_coefficient_polynomial, Submodule.map_span, PolarizedPeriodData]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, NumberFieldPolynomials_1.exi_111, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : auxiliary_coefficient_polynomial N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end AlgebraicCoordinates_1.X
