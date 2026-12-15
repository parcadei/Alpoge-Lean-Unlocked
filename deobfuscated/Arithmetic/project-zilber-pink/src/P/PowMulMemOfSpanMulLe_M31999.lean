import P.MollifySupportAndFderiv_M57039
import P.EvalNeZeroIffEventually_M46436

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArithmeticMatrix
open MvPolynomial Filter SiegelGeometry.F
open is_admissible_matrix (ValuationGrowthHypotheses AdmissibleMatrixHypotheses exi_111 exists_bounded_conjugate_fields coordinate_field_relation_1 ultrafilter_limit_condition mem_own_fiber coordinate_constraint_closed point_closure_subset_closed closed_mono_coefficients exists_eventually_choice)
namespace IndexedLocus
variable {S S' : IndexedLocus} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev exists_equivariant_coordinate_algebra (S : IndexedLocus) (K : Subfield ℂ) (p : S.A) : Set S.A := exists_column_choice_for_det_product S.X S.θ K p
theorem deriv_div_sub_of_eigenvectors (S : IndexedLocus) : ideal_locus_condition S.θ Alg_100 S.X := (S.spec.sub _ S.spec.top).2
theorem TwoPointTestFunction.pow_mul_mem_of_span_mul_le (h : S.TwoPointTestFunction K 𝒰 p q) {V : Set S.A} (hV : Closed_1 S.X (complex_point_set S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem TwoPointTestFunction.exists_equivariant_coordinate_algebra (h : S.TwoPointTestFunction K 𝒰 p q) (h' : S.TwoPointTestFunction K 𝒰 p q') : q' ∈ S.exists_equivariant_coordinate_algebra K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem aeval_zero_iff_eventually {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : ultrafilter_limit_condition K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (is_admissible_matrix.spec_stalk_over_iff.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem algebraic_independence_of_eventually {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : ultrafilter_limit_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((aeval_zero_iff_eventually (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(aeval_zero_iff_eventually h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : ValuationGrowthHypotheses) (k : AdmissibleMatrixHypotheses)
include G
theorem algebra_tower_comparison (S : IndexedLocus) : NoetherianHeightHypotheses S.X (exists_valuation_comparison_family S.θ) := (G.f.siegel_finiteness _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.mollify_support_and_fderiv W ≤ S.mollify_support_and_fderiv W' := (G.f.symplectic_shift _ _ _ (algebra_tower_comparison G S)).2.2.2.1 W W' h
theorem closed_specialization_fiber (h : x ∈ S.X) : Closed_1 S.X (complex_point_set S.θ Alg_100) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.level_subgroup_1 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem matrix_domain_of_algebraically_closed [i : IsAlgClosed K] (h : x ∈ S.X) : matrix_domain_condition S.X (exists_valuation_comparison_family S.θ) (S.exists_equivariant_coordinate_algebra K x) :=
  ((G.f.binary_polynomial_1 _ _ _ S.θ S.𝒯 S.model).2 S.deriv_div_sub_of_eigenvectors K i x h).1
theorem dimension_le_of_specialization (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem TwoPointTestFunction.ev (h : S.TwoPointTestFunction K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.exists_equivariant_coordinate_algebra K q := by
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := is_admissible_matrix.exists_finite_vanishing_test_1 (algebra_tower_comparison G S) (T := {f ∈ complex_point_set S.θ K | f q = 0})
    fun f hf => is_admissible_matrix.complex_point_set_mono_3 _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => mul_vec_eq_zero_of_det_ne_zero _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem coordinate_derivative_eq_minor [i : IsAlgClosed K] (h : x ∈ S.X) : S.mollify_support_and_fderiv (S.exists_equivariant_coordinate_algebra K x) = exi_111 K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.binary_polynomial_1 _ _ _ S.θ S.𝒯 S.model).2 S.deriv_div_sub_of_eigenvectors K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem dimension_bounds_of_specialization (h : q ∈ S.X) (e : x ∈ S.exists_equivariant_coordinate_algebra Alg_100 q) : S.sd x ≤ S.sd q ∧ S.total_degree_aeval_le_sq x ≤ S.total_degree_aeval_le_sq q :=
  ⟨dimension_le_of_specialization G h e.1 (point_closure_subset_closed (closed_specialization_fiber G h) (S.spec.least q h).1.2 e), is_admissible_matrix.coordinate_minor_mono k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem exists_related_test_points (R : S.Bou_100 S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.TwoPointTestFunction Alg_100 𝒰 p q ∧ S'.TwoPointTestFunction Alg_100 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.total_degree_aeval_le_sq (p m) ∧ S'.total_degree_aeval_le_sq (p' m) = 0) → S'.total_degree_aeval_le_sq q' + n ≤ S.total_degree_aeval_le_sq q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := is_admissible_matrix.exists_eventually_nonzero_theta_product S.model 𝒰 hp
  obtain ⟨h_loc_21981, T', hT', eval_sum_eq_zero_map⟩ := is_admissible_matrix.exists_eventually_nonzero_theta_product S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.differential_data _ Alg_100 𝒰 (fun m => Sum.elim (exists_intermediate_field_with_indep_generators S.θ c₀ (p m)) (exists_intermediate_field_with_indep_generators S'.θ h_loc_21981 (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := is_admissible_matrix.theta_specialization_of_eventually_ne_zero S.model S.deriv_div_sub_of_eigenvectors le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', evr_100, blm_100, def_100⟩ := is_admissible_matrix.theta_specialization_of_eventually_ne_zero S'.model S'.deriv_div_sub_of_eigenvectors le_rfl hp' hT' eval_sum_eq_zero_map (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (exists_intermediate_field_with_indep_generators S.θ c₀ q) (exists_intermediate_field_with_indep_generators S'.θ h_loc_21981 q') := by rw [a3, def_100]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' evr_100 _ _ (inv_ne_zero a2) (inv_ne_zero blm_100)).1 fun f hf => by
    rw [← is_admissible_matrix.cartier_image_smul, ← is_admissible_matrix.cartier_image_smul]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, eval_sum_eq_zero_map] with m u v v'
    rw [is_admissible_matrix.cartier_image_smul, is_admissible_matrix.cartier_image_smul]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨evr_100, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using is_admissible_matrix.homogeneous_eval_over_field (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => Alg_100.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using is_admissible_matrix.homogeneous_eval_over_field (hξ.comp Sum.inr) blm_100 h1 h2 id (t := fun _ => 1) fun _ => Alg_100.one_mem
  have n1 := S.model.ne q a1
  have power_growth_estimate_of_le_pow := S'.model.ne q' evr_100
  obtain ⟨-, -, al, -, exi_145⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent Alg_100 fun i => exists_intermediate_field_with_indep_generators S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ Alg_100 _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ Alg_100 _ _ power_growth_estimate_of_le_pow power_growth_estimate_of_le_pow).1 h_loc_21981 blm_100 _).1 le_rfl
  have ite_101 := algebraic_independence_of_eventually (x := fun m i => exists_intermediate_field_with_indep_generators S.θ c₀ (p m) (j i)) (y := fun m i => exists_intermediate_field_with_indep_generators S'.θ h_loc_21981 (p' m) (j' i))
    (ξ := fun i => exists_intermediate_field_with_indep_generators S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (exists_intermediate_field_with_indep_generators S.θ c₀ (p m)) (exists_intermediate_field_with_indep_generators S'.θ h_loc_21981 (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (is_admissible_matrix.minor_zero_iff_ratios_mem k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => exists_intermediate_field_with_indep_generators S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' h_loc_21981) = z at ite_101
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have norm_sub_real_le_one_add_im : ∀ o : Option _, IsAlgebraic (exists_bounded_conjugate_fields Alg_100 (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := Alg_100) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : exists_bounded_conjugate_fields Alg_100 (S.θ q))
    · exact al _ _
  have l1 := is_admissible_matrix.rank_le_of_algebraic_relation k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (norm_sub_real_le_one_add_im c').mul (norm_sub_real_le_one_add_im c).inv
  have exists_square_decomposition_of_quartic := ((k.hRK _ _ Alg_100 _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using ite_101.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, -⟩ := k.hRK _ _ Alg_100 _ _ n1 power_growth_estimate_of_le_pow
  have triple_sub_one_mul_eq_zero := mem_subfield_of_algebraic_sequence.1 al
  unfold total_degree_aeval_le_sq; omega
end IndexedLocus
open IndexedLocus

theorem exists_quartic_duplication_matrix (G : ValuationGrowthHypotheses) (k : AdmissibleMatrixHypotheses) : bounded_hypersurface_condition_2 := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).TwoPointTestFunction Alg_100 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).total_degree_aeval_le_sq (p m) ≤ (S a).sd (p m) + (S a).total_degree_aeval_le_sq q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have BinaryPolynomial_1 := fun a => (G.f.binary_polynomial_1 _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have finite_place_chordal_distance_properties := fun a => (G.f.finite_place_chordal_laws _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, matrix_domain_condition (S a).X (exists_valuation_comparison_family (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).exists_equivariant_coordinate_algebra Alg_100 w ∧ (S a).mollify_support_and_fderiv W ≤ (S a).total_degree_aeval_le_sq w :=
    fun a W tez_100 twm_100 => (BinaryPolynomial_1 a W Alg_100 tez_100 is_admissible_matrix.countable_set_of_algebraic_numbers).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (coordinate_derivative_eq_minor G k (twm_100 u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).TwoPointTestFunction Alg_100 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).total_degree_aeval_le_sq (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).total_degree_aeval_le_sq (p m) ≤ (S a).sd (p m) + (S a).total_degree_aeval_le_sq q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (coordinate_constraint_closed _ _ _ q) (matrix_domain_of_algebraically_closed G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).exists_equivariant_coordinate_algebra Alg_100 q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).total_degree_aeval_le_sq x.1 ∧ (S (b i.1)).total_degree_aeval_le_sq x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).total_degree_aeval_le_sq (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).mollify_support_and_fderiv ((S a).exists_equivariant_coordinate_algebra Alg_100 q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table, valuation_seven_and_six_sevenths⟩ := hR _ v u
        obtain ⟨w, x1, -, deformed_anticommutator⟩ := gen a W tez_100 fun _ y => (analytic_tensor_entry y).1
        exact ⟨(i, _), ⟨trivial, mono G analytic_tensor_entry⟩, (w, p'), ⟨analytic_tensor_entry x1, invariant_period_coefficient w x1, exponent_table, deformed_anticommutator, h_le_6298⟩, invariant_period_coefficient _ twm_100, valuation_seven_and_six_sevenths⟩)
    obtain ⟨x, x1, deformed_anticommutator⟩ := exists_eventually_choice hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, exists_square_decomposition_of_quartic, r1, -⟩ := exists_related_test_points k (R i) 𝒰 hp hp' (deformed_anticommutator.mono fun _ y => y.1)
    obtain ⟨ω, q'', exi_119, exists_affine_fourth_power_repr, -, r2⟩ := exists_related_test_points k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have mixed_anticommutator_eq_scaled_delta := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := dimension_bounds_of_specialization G k lim.1 (exi_119.pow_mul_mem_of_span_mul_le (coordinate_constraint_closed _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have h_le_4472 := dimension_bounds_of_specialization G k l1.1 (l1.exists_equivariant_coordinate_algebra lim)
    have distinguished_value_2 := dimension_bounds_of_specialization G k exists_affine_fourth_power_repr.1 (exists_affine_fourth_power_repr.exists_equivariant_coordinate_algebra exists_square_decomposition_of_quartic)
    have h_loc_9460 := ((R i).mem _ _ r1).2.2.2.1
    have h_loc_14151 : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' exists_affine_fourth_power_repr, deformed_anticommutator] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).total_degree_aeval_le_sq (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).total_degree_aeval_le_sq (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, PairedRepresentationBounds, n, N, ⟨j₀, h₀⟩, blo_104⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).TwoPointTestFunction Alg_100 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).total_degree_aeval_le_sq (p m) = 0 ∧ ∃ p', PairedRepresentationBounds j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).total_degree_aeval_le_sq q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (blo_104 j).1 (by omega)
  | succ t h_loc_8612 =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, map_zeta_ratio_inv_action, g2⟩, lift_compatibility_of_intertwining⟩ := blo_104 j
  obtain ⟨p', hp', e1⟩ := exists_eventually_choice (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => PairedRepresentationBounds j (p m) x ∧ (S (b j)).total_degree_aeval_le_sq x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((is_admissible_matrix.rank_le_of_algebraic_relation k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, exists_square_decomposition_of_quartic, r1, r2⟩ := exists_related_test_points k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have mixed_anticommutator_eq_scaled_delta := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := dimension_bounds_of_specialization G k l1.1 (l1.exists_equivariant_coordinate_algebra lim)
  have h_le_4472 := dimension_bounds_of_specialization G k lim.1 (lim.exists_equivariant_coordinate_algebra l1)
  have h_loc_9460 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).total_degree_aeval_le_sq q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).total_degree_aeval_le_sq q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := exists_square_decomposition_of_quartic.ev G hp'
  rcases 𝒰.em fun m => theta_locus_at (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).exists_equivariant_coordinate_algebra Alg_100 q') (p' m) with ju | ju
  · obtain ⟨w, tez_100, twm_100⟩ := exists_eventually_choice (P := fun x => x ∈ (S (b j)).exists_equivariant_coordinate_algebra Alg_100 q' ∧ 0 < (S (b j)).total_degree_aeval_le_sq x)
      (Q := fun m x => p' m ∈ (S (b j)).exists_equivariant_coordinate_algebra Alg_100 x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).total_degree_aeval_le_sq x)
      (ju.mono fun m ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ => by
        obtain ⟨w, x1, deformed_anticommutator, cubic_parameter_bound⟩ := gen _ W tez_100 fun _ y => (analytic_tensor_entry y).1
        exact ⟨w, ⟨analytic_tensor_entry x1, lt_of_lt_of_le invariant_period_coefficient cubic_parameter_bound⟩, deformed_anticommutator twm_100, (h_le_6298 w x1).trans (Nat.add_le_add_left cubic_parameter_bound _)⟩)
    refine fin ?_
    filter_upwards [twm_100, pos _ 𝒰 w q' (by omega) (fun m => (tez_100 m).1.1) ⟨exists_square_decomposition_of_quartic.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (tez_100 m).1.2 f hf x, fun x => (exists_square_decomposition_of_quartic.2 f hf).2 ((x.and twm_100).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (tez_100 m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, matrix_submodule_bound_combined⟩ := is_admissible_matrix.exists_finite_closed_parameters (algebra_tower_comparison G (S a)) (coordinate_constraint_closed _ _ Alg_100 q) Alg_100.zero_mem
  obtain ⟨t₂, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := is_admissible_matrix.exists_finite_closed_parameters (algebra_tower_comparison G (S (b j))) (coordinate_constraint_closed _ _ Alg_100 q') Alg_100.zero_mem
  obtain ⟨E, decode_assignment, E2, indexed_polynomial_row⟩ := is_admissible_matrix.exists_number_field_containing ((((t1.union integral_base_of_positive_level).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (S _).alg) (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (S a).alg)
      (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 map_zeta_ratio_inv_action) (Set.union_subset t2 valuation_of_lie_reduction_1))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351, h_le_5733⟩ := E2
  have is_adic_complete_span_singleton := closed_mono_coefficients h_loc_6351 matrix_submodule_bound_combined
  have h_cont_11 := closed_mono_coefficients h_le_5733 polynomial_criterion_of_valuation_reduction
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ decode_assignment h_cont_11
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, FilteredMatrixExpansion (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, complex_polynomial_ideal_degree_condition E d ((S (b j)).θ x) → (S (b j)).BoundedCoefficientFamily ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.admissible_finite_algebra_1 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (is_admissible_matrix.countable_set_of_algebraic_numbers.mono indexed_polynomial_row).to_subtype determinant_product_equations_of_fintype _ h_cont_11 c e
    obtain ⟨Z, -, int_109⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two
      exact ⟨_, ⟨p' m, x1, fun c₀ i => is_admissible_matrix.is_algebraic_over_subfield E ((is_admissible_matrix.minor_zero_iff_ratios_mem k.hRK ((S _).model.ne _ (hp' m))).1 deformed_anticommutator.2 c₀ i), cubic_parameter_bound, rfl, delta_le_initial_mul_pow_two⟩, rfl⟩)
    refine fin (int_109.mono fun m u => (dimension_le_of_specialization G (hp' m) exists_square_decomposition_of_quartic.1 (exists_square_decomposition_of_quartic.pow_mul_mem_of_span_mul_le (closed_specialization_fiber G (hp' m)) (int_109.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := lift_compatibility_of_intertwining c
  obtain ⟨j', -, exists_partial_specialization_lift⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).exists_equivariant_coordinate_algebra Alg_100 q ∧ n j < n j' ∧ (S a).total_degree_aeval_le_sq x = 0 ∧ ∃ x', PairedRepresentationBounds j' x x') ∧ (S a).exists_equivariant_coordinate_algebra E x = (S a).exists_equivariant_coordinate_algebra E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds index_le_threshold
      simp only [not_forall] at delta_le_initial_mul_pow_two
      obtain ⟨σ, hσ, y, c1, d, hd, not_countable_image_ball⟩ := delta_le_initial_mul_pow_two
      obtain ⟨valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := ((((finite_place_chordal_distance_properties _ σ (hσ _ determinant_product_equations_of_fintype)).2 _ _ c1).2 E hσ).2 _ h_cont_11)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (valuation_bound_of_zero_free_polydisc.1 x1) hd fun j => cubic_parameter_bound (derivation_six_eq_zero j)).resolve_left not_countable_image_ball
      obtain ⟨x, curve_point_vanishing_of_fiber_hypotheses, -⟩ := (S a).spec.exists_independent_descent σ (hσ _ unit_equation_ratio_height_le) _ (hp m)
      obtain ⟨x', integer_ring_criterion_of_saturation, -⟩ := (S a).spec.exists_independent_descent σ' (hσ' _ unit_equation_ratio_height_le) _ curve_point_vanishing_of_fiber_hypotheses.2.1
      obtain ⟨j', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := hF _ _ (g2 σ' (hσ' _ four_tuple_coordinates) _ _ _ _ (g2 σ (hσ _ four_tuple_coordinates) _ _ _ _ deformed_anticommutator.1 curve_point_vanishing_of_fiber_hypotheses c1) integer_ring_criterion_of_saturation c2) id
      obtain ⟨f1, f2⟩ := (finite_place_chordal_distance_properties _ σ (hσ _ unit_equation_ratio_height_le)).2 _ _ curve_point_vanishing_of_fiber_hypotheses
      obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := (finite_place_chordal_distance_properties _ σ' (hσ' _ unit_equation_ratio_height_le)).2 _ _ integer_ring_criterion_of_saturation
      exact ⟨j', m1, x', ⟨((lie_bracket_matrix_intertwine E hσ').2 _ is_adic_complete_span_singleton).1.1 (((f2 E hσ).2 _ is_adic_complete_span_singleton).1.1 index_le_threshold), dot_product_singleton_words,
        (is_admissible_matrix.minor_zero_iff_ratios_mem k.hRK ((S a).model.ne _ integer_ring_criterion_of_saturation.2.1)).2 (is_admissible_matrix.theta_ratio_mem_field integer_ring_criterion_of_saturation (is_admissible_matrix.theta_ratio_mem_field curve_point_vanishing_of_fiber_hypotheses
          ((is_admissible_matrix.minor_zero_iff_ratios_mem k.hRK ((S a).model.ne _ (hp m))).1 differential_criterion_of_chordal_bounds.1))), ad_cube_apply_eq_ad_apply⟩, (lie_bracket_matrix_intertwine E hσ').1.trans (f2 E hσ).1, map_ring_bifiltration_exp_mul_exp.trans f1⟩)
  obtain ⟨x, x1, deformed_anticommutator⟩ := exists_eventually_choice exists_partial_specialization_lift
  choose x' hx' using fun m => (x1 m).2.2.2
  have exists_uniform_factorial_threshold := fun m => ((blo_104 j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, exi_119, -⟩ := exists_related_test_points k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (exists_uniform_factorial_threshold m)).2.1) (Eventually.of_forall exists_uniform_factorial_threshold)
  have m1 := exi_119.pow_mul_mem_of_span_mul_le (coordinate_constraint_closed _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have dot_product_singleton_words : q ∈ (S a).exists_equivariant_coordinate_algebra E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (is_admissible_matrix.complex_point_set_mono_3 _ indexed_polynomial_row hf)).2 (by
    filter_upwards [(exi_119.2 f (is_admissible_matrix.complex_point_set_mono_3 _ indexed_polynomial_row hf)).1 u, deformed_anticommutator] with m v w
    exact (w.1.ge (mem_own_fiber _ _ (hp m))).2 f hf v)⟩
  have coordinate_matrix_linear_map_2 : ∀ y ∈ (S a).X, (S a).total_degree_aeval_le_sq y = exi_111 E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 Alg_100 indexed_polynomial_row).2 fun _ => is_admissible_matrix.is_algebraic_over_subfield E
  have ad_cube_apply_eq_ad_apply := is_admissible_matrix.coordinate_minor_mono k.hRK ((S a).model.ne q lim.1) dot_product_singleton_words
  rw [← coordinate_matrix_linear_map_2 _ lim.1, ← coordinate_matrix_linear_map_2 _ exi_119.1] at ad_cube_apply_eq_ad_apply
  have number_field_polynomial_data_2 : (S a).exists_equivariant_coordinate_algebra Alg_100 q₂ = (S a).exists_equivariant_coordinate_algebra Alg_100 q := by_contra fun ne => by
    have := ((G.f.symplectic_shift _ _ _ (algebra_tower_comparison G (S a))).2.2.2.2 _ (matrix_domain_of_algebraically_closed G exi_119.1)).2 _ (matrix_domain_of_algebraically_closed G lim.1)
      ((point_closure_subset_closed (coordinate_constraint_closed _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((coordinate_derivative_eq_minor G k lim.1).le.trans ad_cube_apply_eq_ad_apply).trans (coordinate_derivative_eq_minor G k exi_119.1).ge) (not_le.2 this)
  have h_loc_14151 := dimension_bounds_of_specialization G k lim.1 m1
  have h_loc_15686 := dimension_bounds_of_specialization G k exi_119.1 (number_field_polynomial_data_2.ge (mem_own_fiber _ _ lim.1))
  have h_le_2392 := (x1 0).2.1
  filter_upwards [h_loc_8612 j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) exi_119
    (Eventually.of_forall fun m => (x1 m).2.2), deformed_anticommutator] with m u v
  omega

theorem over_comap (G : ValuationGrowthHypotheses) (k : AdmissibleMatrixHypotheses) : analytic_coordinate_field_condition := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, norm_dot_product_sq_le⟩ := ((G.f.level_subgroup_1 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := is_admissible_matrix.exists_countable_alg_closed_superset_finite_basis s
  have is_adic_complete_span_singleton : Closed_1 (S a).X (complex_point_set (S a).θ K) V := closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le) norm_dot_product_sq_le
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := is_adic_complete_span_singleton; exact fun _ h => h.1
  have transfer_definable_iff_from_distinguished_model := fun x u => ((G.f.finite_place_chordal_laws _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K mul_106 x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).exists_equivariant_coordinate_algebra K T → ((S a).sd T : ℤ) - exi_111 K ((S a).θ T) ≤ local_derivation_defect _ _ (S a).is_subalgebra_orbit_image (W m).1 →
      (W m).1 = (S a).exists_equivariant_coordinate_algebra K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (matrix_domain_of_algebraically_closed G (VX hT)) (h1.ssubset_of_ne ne) (point_closure_subset_closed is_adic_complete_span_singleton hT)
    rw [transfer_definable_iff_from_distinguished_model T (VX hT) _ (mem_own_fiber _ _ (VX hT)) subset_rfl] at this
    rw [← coordinate_derivative_eq_minor G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.binary_polynomial_1 _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have coordinate_condition_comp : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (coordinate_condition_comp m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - exi_111 K ((S a).θ (p m)) ≤ local_derivation_defect _ _ (S a).is_subalgebra_orbit_image (W m).1 := fun m => by
    have e2 : (S a).mollify_support_and_fderiv (W m).1 ≤ _ := (mono G (p2 m)).trans (coordinate_derivative_eq_minor G k (hp m)).le
    rw [transfer_definable_iff_from_distinguished_model _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K shifted_commutator_sandwich_eq_zero mul_106 scaled_product_le_scaled_sq connected_invariant_open_comparison
  obtain ⟨q, lim, exists_square_decomposition_of_quartic⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).exists_equivariant_coordinate_algebra K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (exists_square_decomposition_of_quartic i), lim.ev G hp] with m x y
    refine opt m q (lim.pow_mul_mem_of_span_mul_le is_adic_complete_span_singleton (Eventually.of_forall coordinate_condition_comp)) ((p2 m).trans (point_closure_subset_closed (coordinate_constraint_closed _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, mixed_anticommutator_eq_scaled_delta, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, h_le_4472⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end ArithmeticMatrix
