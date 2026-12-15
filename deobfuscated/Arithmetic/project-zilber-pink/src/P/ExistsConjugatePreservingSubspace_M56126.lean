import P.SupportCardAndExponentsLe_M14261
import P.ExistsConjugatePreservingSubspace_M58029

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Height
open PolynomialMatrix_4 (ContainsSpecialLinear_1 exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation (padic_series_coeff padic_series_coeff_nonneg coefficient_le_height height_eq_of_complex_coordinates_eq)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem ScaledLaurentMonomialData.mono (h : ScaledLaurentMonomialData X Z z I P) (l : X ≤ Y) : ScaledLaurentMonomialData Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem ScaledLaurentMonomialData.map {K : Type} [Field K] (h : ScaledLaurentMonomialData X Z z I P) (φ : F →+* K) : ScaledLaurentMonomialData X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((map_monic_division (v := 0) φ f).1.trans e)), h.sz,
    fun j => (map_monic_division (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((map_monic_division (v := 0) φ _).1.trans e)), h.free⟩
theorem derivation_aeval_chain_rule_2 (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = exists_monic_division_degree_bound z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [coefficient_derivative_c]; simp
  | add p q hp hq => rw [map_add, map_add, eventually_transform_add_1, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, deriv_mul_eventually, hp, aeval_X, coordinate_vanishes_on_variable]; rfl
theorem coordinate_eq_sum_lattice_basis (sep : ∀ j, aeval (z ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, exists_monic_division_degree_bound z v (rename (option_elim_comp_1 I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * siegel_lattice_integrality z I P s j := by
  simp only [siegel_lattice_integrality, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((aeval_option_chain_rule v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem lattice_evaluation_kronecker_delta [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    siegel_lattice_integrality z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [siegel_lattice_integrality, h, e, Pi.single_apply, eq_comm]

theorem product_locus_dimension_bound : product_locus_dimension_bound_1 := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m int_109
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := exists_transcendence_basis_of_valuations (h.map φ) hY m int_109
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (map_monic_division (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * siegel_lattice_integrality ζ I P s j) → ∀ f, aeval ζ f = 0 → exists_monic_division_degree_bound ζ v f = 0 := fun v wed_100 f e => by
    obtain ⟨δ, hδ⟩ := ApproximateDerivation_1.exists_derivation_of_transcendence_basis _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := coordinate_eq_sum_lattice_basis sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← derivation_aeval_chain_rule_2, b _ (zero_free_polydisc_rename (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [wed_100 j, this]
    rw [this, ← derivation_aeval_chain_rule_2, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 h_loc_11149 f e => (aeval_monic_division _ _).trans
    (key _ (coordinate_eq_sum_lattice_basis sep fun j => (aeval_monic_division _ _).symm.trans (h_loc_11149 j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ option_elim_comp_1 I j) (pderiv none (P j)) ≠ 0) →
      aeval y (exists_monic_division_degree_bound MvPolynomial.X (fun l => -rename (option_elim_comp_1 I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (option_elim_comp_1 I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ option_elim_comp_1 I j) (pderiv none (P j))) * exists_monic_division_degree_bound y (siegel_lattice_integrality y I P s) f := fun K _ y hy => by
    rw [aeval_monic_division, exists_monic_division_degree_bound, exists_monic_division_degree_bound, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, siegel_lattice_integrality, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [lattice_evaluation_kronecker_delta h.free]) f e)), ev⟩

variable [CharZero F]

theorem ScaledLaurentMonomialData.lattice_value_mem_submodule (h : ScaledLaurentMonomialData Y Z z I P) (hY : ContainsSpecialLinear_1 Y) (m : Fintype.card ι ≤ Y) (int_109 : exists_ring_maps_with_nilpotent_images 20 Y ≤ Z) (s : σ) :
    siegel_lattice_integrality z I P s ∈ bounded_evaluation_submodule Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := product_locus_dimension_bound _ _ _ _ _ _ _ _ h hY m int_109
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem RationalBoxApproximation.exists_curve_derivation_bound [Fintype γ] (h : RationalBoxApproximation X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    ScaledLaurentMonomialData (exists_ring_maps_with_nilpotent_images 4 X) (exists_ring_maps_with_nilpotent_images 40 Y) z (Sum.elim J (c ∘ I)) P ∧ ScaledLaurentMonomialData (exists_ring_maps_with_nilpotent_images 4 X) (exists_ring_maps_with_nilpotent_images 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ bounded_evaluation_submodule Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (PolynomialMatrix_4.term_le_fibre_bound 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := rational_matrix_bound.exists_curve_derivation_bound h.trace_span_of_paired_scalars (le_trans (by norm_num) h.exi_138) (l.trans (PolynomialMatrix_4.term_le_fibre_bound 40 Y)) c
  have e : X + X * X ≤ exists_ring_maps_with_nilpotent_images 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.exi_138
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • siegel_lattice_integrality z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).lattice_value_mem_submodule (h.exi_138.mono l) (h.card.trans l)
      (PolynomialMatrix_4.refinement_mono_left (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, lattice_evaluation_kronecker_delta a.free]
  simp

theorem RationalBoxApproximation.lift [Fintype γ] (h : RationalBoxApproximation X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ bounded_evaluation_submodule (exists_ring_maps_with_nilpotent_images 4 X) (z ∘ e)) :
    ∃ v ∈ bounded_evaluation_submodule Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.exists_curve_derivation_bound e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.lift_unique_of_jacobian (sub_mem (mem_coordinate_space_comp (finite_submodule_antitone h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem RationalBoxApproximation.exists_extension_mem_evaluation_span {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : RationalBoxApproximation X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ bounded_evaluation_span (exists_ring_maps_with_nilpotent_images 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ bounded_evaluation_span Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, mem_span_iff_zero_extension.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : Equ_100} [NumberField k]
theorem number_field_finrank_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem exc_101 (x : ι → k) : 0 ≤ ht x := (height_eq_of_complex_coordinates_eq x).symm ▸ Finset.sum_nonneg fun i _ => padic_series_coeff_nonneg _
theorem height_comp_injective_le (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [height_eq_of_complex_coordinates_eq, height_eq_of_complex_coordinates_eq]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => padic_series_coeff (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => padic_series_coeff_nonneg _)
theorem height_sum_elim_1 (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [height_eq_of_complex_coordinates_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem padic_coeff_sum_le {α : Type} (s : Finset α) (x : α → k) : padic_series_coeff (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, padic_series_coeff (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [padic_series_coeff, ← Finset.sum_div]
  rw [div_le_iff₀ number_field_finrank_pos, add_mul, div_mul_cancel₀ _ number_field_finrank_pos.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) number_field_finrank_pos.le) _)
theorem complex_transform_mul (x y : k) : padic_series_coeff (x * y) ≤ padic_series_coeff x + padic_series_coeff y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) number_field_finrank_pos.le).trans_eq (add_div _ _ _)
theorem padic_series_coeff_int_cast_le (n : ℤ) : padic_series_coeff (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, padic_series_coeff (n : k) ≤ n := fun n => by simpa [padic_series_coeff] using padic_coeff_sum_le (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [padic_series_coeff, logHeight₁_neg] using this n
theorem height_eval_le_2 (t : σ → k) {f : MvPolynomial σ ℤ} (h : WeightedIrreducibilityBounds X f) :
    padic_series_coeff (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := level_subgroup.analytic_composition_bound _ _ _ _ h
  have t0 := exc_101 t
  rw [f.as_sum, map_sum]
  refine (padic_coeff_sum_le _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [aeval_monomial_eq_prod, eq_intCast]
    refine (complex_transform_mul _ _).trans (add_le_add ((padic_series_coeff_int_cast_le _).trans (h2 μ)) ((is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation.padic_coeff_prod_pow_le _).trans ?_))
    rw [height_eq_of_complex_coordinates_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [padic_series_coeff, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (padic_series_coeff_nonneg _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (support_card_and_exponents_le h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem ScaledLaurentMonomialData.ht {z : ι → k} (h : ScaledLaurentMonomialData X Z z I P) (hX : ContainsSpecialLinear_1 X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ exists_ring_maps_with_nilpotent_images 12 X * (is_admissible_matrix.galois_equivariant_correspondence_growth.ht (z ∘ I) + 1) := by
  have t0 := exc_101 (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ exists_ring_maps_with_nilpotent_images 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .measure_singleton_eq_zero le_rfl | exact .measure_singleton_eq_zero ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .bounded_projection_nat_cast (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [height_eq_of_complex_coordinates_eq, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, padic_series_coeff (((U (P j)).map (eval_int_mv_polynomial (z ∘ I))).coeff i) ≤ K * (is_admissible_matrix.galois_equivariant_correspondence_growth.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact height_eval_le_2 _ (projective_embedding_coeff (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((aeval_option_eq_eval_extra_variable (z ∘ option_elim_comp_1 I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [aeval_option_eq_eval_extra_variable, univariate_pderiv_none, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := eval_int_mv_polynomial (z ∘ I))).trans (nat_degree_le_of_embedding (h.sz j))
  change ((U (P j)).map (eval_int_mv_polynomial (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (eval_int_mv_polynomial (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (eval_int_mv_polynomial (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have analytic_at_of_local_condition : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (is_admissible_matrix.galois_equivariant_correspondence_growth.K.log_height_le_sum_coeff_heights (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ analytic_at_of_local_condition, neg_add_cancel])) (number_field_finrank_pos (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ number_field_finrank_pos.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (complex_transform_mul (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (is_admissible_matrix.galois_equivariant_correspondence_growth.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * is_admissible_matrix.galois_equivariant_correspondence_growth.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem RationalBoxApproximation.ht [Fintype γ] {z : ι → k} (h : RationalBoxApproximation X Y z) (c : γ → ι) (h0 : ∀ v ∈ bounded_evaluation_submodule Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ exists_ring_maps_with_nilpotent_images 16 X * (is_admissible_matrix.galois_equivariant_correspondence_growth.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.exists_curve_derivation_bound c
  have one : 1 ≤ exists_ring_maps_with_nilpotent_images 40 Y := le_trans (by norm_num) (((h.exi_138.exists_ring_maps_with_nilpotent_images 4).mono h.le).exists_ring_maps_with_nilpotent_images 40)
  have m := h.card.trans (PolynomialMatrix_4.term_le_fibre_bound 4 X)
  have := a.ht (h.exi_138.exists_ring_maps_with_nilpotent_images 4) m ((Fintype.card_le_of_injective _ (injective_of_indep_comp a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.lift_unique_of_jacobian (mem_coordinate_space_comp (finite_submodule_antitone h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [PolynomialMatrix_4.map_polynomial_map, Sum.comp_elim, height_sum_elim_1, height_eq_of_complex_coordinates_eq (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (height_comp_injective_le (z ∘ c) (injective_of_indep_comp b.ind one)) 1) (Nat.cast_nonneg _))
end

end differentiable_function_integral_estimate.rational_matrix_bound
