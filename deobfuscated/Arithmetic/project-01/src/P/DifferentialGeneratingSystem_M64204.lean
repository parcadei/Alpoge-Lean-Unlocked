import P.PolynomialExpressionBoundMapOfMonomial_M42234
set_option autoImplicit false

namespace ValuedFieldExtensions_3.EmbeddingParameters
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425
noncomputable section
variable {σ : RationalUltrascale}

theorem variable_not_mem_ideal {D : ModularDivisibilityData σ} (c : D.modular_divisibility_data_condition) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem exists_normalized_nonvanishing_point {D : ModularDivisibilityData σ} (c : D.modular_divisibility_data_condition) (j) {G : OrthogonalTripotentDecomposition D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (variable_not_mem_ideal c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (normalize_coordinate_mem _ hx z.2).1, (normalize_coordinate_mem _ hx z.2).2, (aeval_smul_of_is_homogeneous_3 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem exists_modular_data_containing_basis (D : ModularDivisibilityData σ) (c : D.modular_divisibility_data_condition) (n : ℕ) :
    ∃ D' : ModularDivisibilityData σ, D'.modular_divisibility_data_condition ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := exists_normalized_nonvanishing_point c j (isHomogeneous_X _ j) (variable_not_mem_ideal c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → OrthogonalTripotentDecomposition D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have mul_vec_eq_zero_of_det_ne_zero : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, exists_ball_eventually_regular (s v) x l = x l + v l * x j := fun v x l => by simp [exists_ball_eventually_regular, hs]
    obtain ⟨v, wed_100⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [wed_100]
    have r : ∀ l, ArithmeticProjectorData (v l) := fun l => by
      rw [wed_100, Function.update_apply]
      split_ifs
      exacts [by simpa using arithmetic_projector_rat_cast 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := polynomial_expression_bound_map_of_monomials D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => mul_vec_eq_zero_of_det_ne_zero v x l ▸ projector_data_add_single (k l) (arithmetic_projector_mul (r l) (k j))) fun x k l => mul_vec_eq_zero_of_det_ne_zero (-v) x l ▸ projector_data_add_single (k l) (arithmetic_projector_mul (local_period_chart_neg (r l)) (k j))
    refine ⟨h.exists_limit_polynomial_system, h.tendsto_of_completion_fixed c, m, fun (i : Fin (D'.M + 1)) hi => h.pow_mul_mem_of_span_mul_le (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [mul_vec_eq_zero_of_det_ne_zero, v0, p1]
      · simp [mul_vec_eq_zero_of_det_ne_zero, wed_100, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [mul_vec_eq_zero_of_det_ne_zero, e.symm]
def DifferentialGeneratingSystem (D : ModularDivisibilityData σ) : Prop := D.modular_divisibility_data_condition ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem exists_differential_generating_system_2 (D : ModularDivisibilityData σ) (c : D.modular_divisibility_data_condition) : ∃ D' : ModularDivisibilityData σ, DifferentialGeneratingSystem D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := exists_modular_data_containing_basis D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; variable_not_mem_ideal c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ (v x : Fin (D.M + 1) → σ.Q) l, exists_ball_eventually_regular (s v) x l = v l * x (t l) := fun v x l => by simp [exists_ball_eventually_regular, hs]
  obtain ⟨h, a, b⟩ := polynomial_expression_bound_map_of_monomials D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => mul_vec_eq_zero_of_det_ne_zero _ x l ▸ arithmetic_projector_mul (hp.2.2.1 l) (k _))
    fun x k l => mul_vec_eq_zero_of_det_ne_zero _ x l ▸ arithmetic_projector_mul (inverse_entry_projector_estimate (hp.2.2.1 _)) (k _)
  refine ⟨h.exists_limit_polynomial_system, ⟨h.tendsto_of_completion_fixed c, h.pow_mul_mem_of_span_mul_le (x := 1) ?_, fun i : Fin (D.M + 1) => h.pow_mul_mem_of_span_mul_le (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [mul_vec_eq_zero_of_det_ne_zero] : p = exists_ball_eventually_regular (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (sum_filtration_increments_smul _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [mul_vec_eq_zero_of_det_ne_zero, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [mul_vec_eq_zero_of_det_ne_zero, n, this]
  · have := (congrFun (h.addition_formula_derivatives hp.2.1) 0).symm.trans (h.coordinate_map_preserves_zeros hp.2.1 _ k)
    rw [b, Pi.smul_apply, mul_vec_eq_zero_of_det_ne_zero, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : ModularDivisibilityData σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem exists_bounded_generating_system (transfer_definable_iff_from_distinguished_model : admissible_growth) (D : ModularDivisibilityData σ) (c : D.modular_divisibility_data_condition) : ∃ D' : ModularDivisibilityData σ, DifferentialGeneratingSystem D' ∧ HasBoundedRelationComplexity (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := exists_differential_generating_system_2 D c
  obtain ⟨a, F, a0, hF, d⟩ := transfer_definable_iff_from_distinguished_model ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ cont_diff_at_complex_linear_apply D.F x 0 ≠ 0} D.prime D.hom
    (induced_element_map _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := exists_normalized_nonvanishing_point c 0 (g.mul (induced_element_map _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.trace_span_of_paired_scalars x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • cont_diff_at_complex_linear_apply D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, normalize_coordinate_mem _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, exists_ball_eventually_regular (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : LinearSubstitutionData D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.regular_point_mem_domain k, fun k => i x ▸ h.permuted_entry_mem_differential_terms k⟩
  have q : S h.exists_limit_polynomial_system = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.exists_limit_polynomial_system, ⟨h.tendsto_of_completion_fixed c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem exists_finite_relation_witness {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (OrthogonalTripotentDecomposition M Q)}
    {F : Fin (M + 1) → OrthogonalTripotentDecomposition M Q} (h : HasBoundedRelationComplexity E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → HasBoundedRelationComplexity E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := OrthogonalTripotentDecomposition M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (OrthogonalTripotentDecomposition M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (OrthogonalTripotentDecomposition M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem exi_138 (D : ModularDivisibilityData σ) (c : D.modular_divisibility_data_condition) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => affineHeight_1 (exists_finite_level_representatives x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := mem_of_determinant_product_equations D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.exists_rational_shift_diagonal (fun n i (z : Fin (D.M + 1) → base_field) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : base_field), m < n ∧ (cont_diff_at_complex_linear_apply (D.f i))^[n] z = c • (cont_diff_at_complex_linear_apply (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeight_1 z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : OrthogonalTripotentDecomposition D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := exists_normalized_nonvanishing_point c 0 (IsHomogeneous.prod (normalized_coordinates_of_degree_bound n).toFinset _ _ fun a _ => l (algebraMap base_field σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [eventually_eq_of_equal_invariants.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (normalized_coordinates_of_degree_bound n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap base_field σ.Q a := σ.quotient_eq_iff_eventually_eq.2 ((k.and (σ.submodule_limit_of_constant a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.exists_submodule_limit_model_1, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
      have eval_zero_combination_eq_sq : exists_finite_level_representatives x i 0 = 1 := by rw [exists_finite_level_representatives, x0, e2]
      refine ⟨exists_finite_level_representatives x i, ⟨eval_zero_combination_eq_sq, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨finite_prime_condition_of_max_valuation_diff j, ?_⟩) rfl⟩
      have h_loc_14860 : ![1, σ.rep (x j) i] = exists_finite_level_representatives x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨eval_zero_combination_eq_sq.symm, rfl⟩)
      exact (congrArg affineHeight_1 h_loc_14860).trans_le ((affine_height_comp_le (exists_finite_level_representatives x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := exists_eventually_representative z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : base_field), m < n ∧ (cont_diff_at_complex_linear_apply (D.f i))^[n] z = c • (cont_diff_at_complex_linear_apply (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeight_1 z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.quotient_eq_iff_eventually_eq.2 (((k 0).and σ.exists_submodule_limit_model_1).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem exists_homogeneous_of_bounded_polynomial (transfer_definable_iff_from_distinguished_model : admissible_growth) : dehomogenization_coeff_spec_1 := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := exists_bounded_generating_system transfer_definable_iff_from_distinguished_model D c
  obtain ⟨T, t1, t2⟩ := exists_finite_relation_witness d
  obtain ⟨x, hx, t⟩ := exi_138 D c
  choose W tez_100 twm_100 using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z map_zeta_ratio_inv_action l determinant_product_equations_of_fintype using fun q : Σ a : T, W a => tez_100 q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, map_zeta_ratio_inv_action _], by simp, fun q => by simp⟩
  let σ' : RationalUltrascale := ⟨σ.I, σ.U, fun i => affineHeight_1 (exists_finite_level_representatives y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact affine_height_comp_le (exists_finite_level_representatives y.uncurry i) fun j => (g none, j)) t⟩
  have d : HasBoundedRelationComplexity (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (h_le_4472 _) _).trans (determinant_product_equations_of_fintype _)⟩) (twm_100 ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, homogeneous_entries := D.homogeneous_entries, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, trace_span_of_paired_scalars := D.trace_span_of_paired_scalars, dense := D.dense, tendsto_of_completion_fixed := c, frame := e
    s := _, y := y, mem := mixed_anticommutator_eq_scaled_delta, one := σ'.projective_generator_bound_eq_one, transfer_definable_iff_from_distinguished_model := d }⟩⟩

end
end ValuedFieldExtensions_3.EmbeddingParameters
