import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem ThresholdIndexedPath.eve_100 {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem ThresholdIndexedPath.mono {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ∀ M, 0 < M → P M → Q M) : ThresholdIndexedPath Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem exists_eventually_choice {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem homogeneous_ideal_vanishes_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem vanishes_iff_of_homogeneous_elimination {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.complex_point_set θ K) {a b : A}
    (h : HomogeneousEliminationData (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, homogeneous_ideal_vanishes_smul hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem projective_choice_eq {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : HomogeneousEliminationData (θ a) (θ b)) :
    F.exists_column_choice_for_det_product X θ K b = F.exists_column_choice_for_det_product X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [vanishes_iff_of_homogeneous_elimination hf h]
theorem mem_own_fiber {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.exists_column_choice_for_det_product X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem coordinate_constraint_closed {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.Closed_1 X (F.complex_point_set θ K) (F.exists_column_choice_for_det_product X θ K a) :=
  ⟨{f ∈ F.complex_point_set θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem point_closure_subset_closed {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.Closed_1 X (F.complex_point_set θ K) V) (h : a ∈ V) : F.exists_column_choice_for_det_product X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem complex_point_set_mono_3 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.complex_point_set θ K ⊆ F.complex_point_set θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem closed_mono_coefficients {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.Closed_1 X (F.complex_point_set θ K) V) : F.Closed_1 X (F.complex_point_set θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (complex_point_set_mono_3 θ h), b⟩

theorem mem_algebraic_numbers_iff_1 {x : ℂ} : x ∈ F.Alg_100 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem countable_set_of_algebraic_numbers : (F.Alg_100 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraic_numbers_iff_1.1 h
instance : Countable F.Alg_100 := countable_set_of_algebraic_numbers.to_subtype
theorem mem_of_is_algebraic {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem is_algebraic_over_subfield (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.Alg_100) : IsAlgebraic E x := (mem_algebraic_numbers_iff_1.1 h).tower_top E
theorem algebraic_closure_le_factor_field (K : Subfield ℂ) [IsAlgClosed K] : F.Alg_100 ≤ K := fun _ h => mem_of_is_algebraic (is_algebraic_over_subfield K h)
theorem automorphism_mem_algebraic (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.Alg_100) : σ x ∈ F.Alg_100 :=
  mem_algebraic_numbers_iff_1.2 ((mem_algebraic_numbers_iff_1.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem exists_number_field_containing {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.Alg_100) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.Alg_100 := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (mem_algebraic_numbers_iff_1.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem exp_inv_twice_square_mem_algebraic_numbers {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.Alg_100 := by
  refine mem_algebraic_numbers_iff_1.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem spec_stalk_over_iff {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem over_bind {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 h
  choose f' hf' using fun i => spec_stalk_over_iff.1 (hf i)
  exact spec_stalk_over_iff.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem variable_over_subfield {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := spec_stalk_over_iff.2 ⟨X i, map_X _ _⟩
theorem constant_over_subfield {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  spec_stalk_over_iff.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := spec_stalk_over_iff.1 h
  obtain ⟨Q, rfl⟩ := spec_stalk_over_iff.1 h'
  exact spec_stalk_over_iff.2 ⟨P * Q, map_mul _ _ _⟩
theorem eval_bind_2 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem ultrafilter_limit_condition.is_homogeneous_bind_bihomogeneous {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : ultrafilter_limit_condition K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    ultrafilter_limit_condition K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [eval_bind_2] using h _ (over_bind hP f hf)
theorem ultrafilter_limit_condition.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : ultrafilter_limit_condition K 𝒰 x ξ)
    (e : σ → τ) : ultrafilter_limit_condition K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.is_homogeneous_bind_bihomogeneous (fun i => X (e i)) fun i => variable_over_subfield K _
theorem exists_homogeneous_substitution {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (spec_stalk_over_iff.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem coordinate_minor_mono (hR : weierstrass_rational_function_3) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.exists_column_choice_for_det_product X θ K b) : exi_111 K (θ a) ≤ exi_111 K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, variable_over_subfield K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := exists_homogeneous_substitution (spec_stalk_over_iff.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem minor_zero_iff_ratios_mem (hR : weierstrass_rational_function_3) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    exi_111 K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ exi_111 K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (mem_of_is_algebraic ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem rank_le_of_algebraic_relation (hR : weierstrass_rational_function_3) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : coordinate_field_relation_1 K x y) : exi_111 K y ≤ exi_111 K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem mem_complexification_mono {G : ℕ} {𝔩 h_arg_6425 : Lie G} (h : 𝔩 ≤ h_arg_6425) : exists_uniform_bound_of_small_sq_integral 𝔩 ≤ exists_uniform_bound_of_small_sq_integral h_arg_6425 := Submodule.span_mono (Set.image_mono h)
theorem dyadic_bound_mono {G : ℕ} {𝔩 h_arg_6425 : Lie G} (h : 𝔩 ≤ h_arg_6425) (T : WittCoordinateLift G) : dyadic_quadratic_valuation_bound 𝔩 T ≤ dyadic_quadratic_valuation_bound h_arg_6425 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem auxiliary_set_mono {𝔩 h_arg_6425 : Lie (g + r)} (h : 𝔩 ≤ h_arg_6425) (T : WittCoordinateLift (g + r)) : analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T := fun _ a => ⟨a.1, mem_complexification_mono h a.2⟩
theorem mem_analytic_sequence_of_transform (𝔩 : Lie (g + r)) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T := ⟨h, by simp⟩
theorem SmallRangeSequence.mem_auxiliary_sequence_of_small_range {𝔥 : Lie (g + r)} {T₀ T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T₀) : T ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T₀ ↔ SmallRangeSequence 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (exists_uniform_bound_of_small_sq_integral 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (exists_uniform_bound_of_small_sq_integral 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem SmallRangeSequence.chart_fiber_eq {𝔥 : Lie (g + r)} {T₀ T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T₀) (h' : SmallRangeSequence 𝔥 T) : analytic_sequence_of_auxiliary_hypotheses 𝔥 T = analytic_sequence_of_auxiliary_hypotheses 𝔥 T₀ := by
  ext x; rw [h.mem_auxiliary_sequence_of_small_range, h'.mem_auxiliary_sequence_of_small_range]
theorem SmallRangeSequence.up {𝔥 h_arg_9587 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (h : SmallRangeSequence 𝔥 T) (hl : 𝔥 ≤ h_arg_9587) (hp : ∀ A ∈ h_arg_9587, rational_block_condition A) : SmallRangeSequence h_arg_9587 T :=
  ⟨h.1, hp, mem_complexification_mono hl h.2.2⟩
theorem one_matrix_action {G : ℕ} (T : WittCoordinateLift G) : arithmeticAction_1 (1 : GermExpressionBound G).1 T = T := by
  have : ((1 : GermExpressionBound G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction_1, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem mem_orbit_closure_of_mem {G : ℕ} (Γ : Subgroup (GermExpressionBound G)) {X : Set (WittCoordinateLift G)} {T : WittCoordinateLift G} (h : T ∈ X) : T ∈ mem_of_iterate_smul_relation Γ X :=
  ⟨1, Γ.one_mem, T, h, (one_matrix_action T).symm⟩
theorem orbit_locus_mono {G : ℕ} (Γ : Subgroup (GermExpressionBound G)) {X Y : Set (WittCoordinateLift G)} (h : X ⊆ Y) : mem_of_iterate_smul_relation Γ X ⊆ mem_of_iterate_smul_relation Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem homogeneous_bound_prod_pow {𝔩 : Lie (g + r)} {N N' : ℕ} (h : PolynomialExpressionBound 𝔩 N) (hN : N ≤ N') : PolynomialExpressionBound 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem germ_value_mul {G : ℕ} (γ δ : GermExpressionBound G) : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem inverse_matrix_mul_self {G : ℕ} (γ : GermExpressionBound G) : exists_derivation_over_algebraic_extension γ⁻¹.1 = (exists_derivation_over_algebraic_extension γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← germ_value_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem rational_and_local_matrix_data_symm {G : ℕ} (γ : GermExpressionBound G) {𝔩 h_arg_6425 : Lie G} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ⁻¹.1) h_arg_6425 𝔩 := fun A => by
  have e : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
    rw [← germ_value_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← inverse_matrix_mul_self, ← inverse_matrix_mul_self, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem modular_condition_of_analytic_extension (h5 : analytic_continuity_condition_1) (h_loc_102 : annihilator_analytic_extension_condition) : annihilator_analytic_continuation_condition := by
  intro g r 𝔮 𝔟 h_arg_4013 𝔲 admissible_subobject a a' s hu ha hw ha'
  obtain ⟨⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, rational_block_condition A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, SmallRangeSequence 𝔮 T → lie_subspace_compatible 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans exists_square_decomposition_of_quartic)
  have exists_spanning_field_generators : ∀ 𝔥 T, SmallRangeSequence 𝔥 T → lie_subspace_compatible 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have matrix_relation_of_mem : SmallRangeSequence 𝔮 a' := ha'.up exi_119 ha.2.1
  obtain ⟨h_ne_zero_16, exists_diagonalizing_matrix, combine_algebra_blocks⟩ := (h_loc_102 g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (h_loc_102 g r h_arg_4013 a'' (exists_spanning_field_generators _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up exi_119 ha.2.1))
  have m' : dyadic_quadratic_valuation_bound (h_arg_4013 ⊓ 𝔟) a' = Module.finrank ℚ admissible_subobject := by
    rw [← m'']
    refine ((h_loc_102 g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((h_loc_102 g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.mem_auxiliary_sequence_of_small_range.2 ha', hw⟩
  have auxiliary_polynomial_substitution_1 : ∀ S ∈ admissible_subobject, S.IsSymm := fun S hS => by
    have := (pb _ ((exists_affine_fourth_power_repr.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [PlaceSpecialization, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' matrix_relation_of_mem.1).2.2.2.2.2 admissible_subobject auxiliary_polynomial_substitution_1
  have scaled_det_eq_of_mem_span : ∀ T 𝔥, SmallRangeSequence 𝔥 T → subobject_of_weighted_submodule T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : witt_lie_lift 𝔲 a ≤ 𝔮 := sup_le (scaled_det_eq_of_mem_span _ _ ha) (hu.trans l1)
  have mem_subfield_of_algebraic_sequence : witt_lie_lift admissible_subobject a' ≤ h_arg_4013 := sup_le (scaled_det_eq_of_mem_span _ _ ha') (exists_affine_fourth_power_repr.trans inf_le_left)
  have A1 : SmallRangeSequence (witt_lie_lift 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : SmallRangeSequence (witt_lie_lift admissible_subobject a') a' := (f a' matrix_relation_of_mem.1).1.up le_sup_left fun A h => ha'.2.1 A (mem_subfield_of_algebraic_sequence h)
  have s1 := ((h_loc_102 g r 𝔟 a (nb a ha)).2.2.2.1 _ (exists_spanning_field_generators _ _ A1)).2.2.2.2 (u1.trans exists_square_decomposition_of_quartic)
  have s2 := ((h_loc_102 g r 𝔟 a' h_ne_zero_16).2.2.2.1 _ (exists_spanning_field_generators _ _ A2)).2.2.2.2 (mem_subfield_of_algebraic_sequence.trans (exi_119.trans exists_square_decomposition_of_quartic))
  have vector_submodule_of_matrix : SmallRangeSequence (𝔟 ⊔ witt_lie_lift 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have differential_field_condition_11 : SmallRangeSequence (𝔟 ⊔ witt_lie_lift admissible_subobject a') a' := A2.up le_sup_right s2.1.2.1
  have h_le_5021 : SmallRangeSequence (𝔟 ⊔ witt_lie_lift 𝔲 a) a' := vector_submodule_of_matrix.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_left _ hw)
  have analytic_at_zero_iff_eventually_power_series : SmallRangeSequence (𝔟 ⊔ witt_lie_lift admissible_subobject a') a := differential_field_condition_11.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_left _ (exists_diagonalizing_matrix ▸ mem_analytic_sequence_of_transform 𝔟 ha.1))
  have e : 𝔟 ⊔ witt_lie_lift admissible_subobject a' = 𝔟 ⊔ witt_lie_lift 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (scaled_det_eq_of_mem_span _ _ h_le_5021) ((exists_affine_fourth_power_repr.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (scaled_det_eq_of_mem_span _ _ analytic_at_zero_iff_eventually_power_series) (hu.trans le_sup_left)))
  have e1 := ((h_loc_102 g r _ a s1.1).2.1 a' (vector_submodule_of_matrix.mem_auxiliary_sequence_of_small_range.2 h_le_5021)).2.2
  have e2 : dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift admissible_subobject a') a' = Module.finrank ℚ admissible_subobject :=
    le_antisymm (m' ▸ dyadic_bound_mono (le_inf (inf_le_right.trans mem_subfield_of_algebraic_sequence) inf_le_left) _)
      (mu ▸ dyadic_bound_mono (le_inf (exists_affine_fourth_power_repr.trans inf_le_right) le_sup_right) _)
  have t := (h_loc_102 g r 𝔟 a' h_ne_zero_16).2.2.2.1 _ (exists_spanning_field_generators _ _ ha')
  have mul_vec_eq_zero_of_det_ne_zero := t.2.2.2.2 (exi_119.trans exists_square_decomposition_of_quartic)
  have spe_100 : dyadic_quadratic_valuation_bound 𝔮 a' ≤ dyadic_quadratic_valuation_bound (𝔟 ⊔ h_arg_4013) a' := by
    refine le_trans (((h_loc_102 g r 𝔮 a' (exists_spanning_field_generators _ _ matrix_relation_of_mem)).2.2.2.1 _ mul_vec_eq_zero_of_det_ne_zero.1).2.2.2.1.1 fun T hT => ?_) (dyadic_bound_mono inf_le_right _)
    have hT' := matrix_relation_of_mem.mem_auxiliary_sequence_of_small_range.1 hT
    obtain ⟨T', tez_100, twm_100, -⟩ := ex T hT'
    refine (ha'.up le_sup_right mul_vec_eq_zero_of_det_ne_zero.1.2.1).mem_auxiliary_sequence_of_small_range.2 ⟨hT.1, mul_vec_eq_zero_of_det_ne_zero.1.2.1, ?_⟩
    simpa using (exists_uniform_bound_of_small_sq_integral (𝔟 ⊔ h_arg_4013)).sub_mem (mem_complexification_mono le_sup_right twm_100.2.2) (mem_complexification_mono le_sup_left tez_100.2)
  have finite_prime_condition_of_max_valuation_diff := dyadic_bound_mono (sup_le l1 exi_119) a'
  have integral_polynomial_hypothesis_of_aux_conditions := ((h_loc_102 g r 𝔮 a (exists_spanning_field_generators _ _ ha)).2.1 a' (ha.mem_auxiliary_sequence_of_small_range.2 matrix_relation_of_mem)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have h_le_3643 := mul_vec_eq_zero_of_det_ne_zero.2
  rw [e] at s2'
  rw [inf_comm] at m' exists_affine_fourth_power_repr
  refine ⟨by omega, by omega, ?_⟩
  rw [← exists_diagonalizing_matrix, ← t.2.1]
  refine Set.Subset.antisymm (((h_loc_102 g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (auxiliary_set_mono exists_affine_fourth_power_repr _)
  rw [m', ← mu]; exact dyadic_bound_mono (le_inf exists_affine_fourth_power_repr le_rfl) _
end is_admissible_matrix
