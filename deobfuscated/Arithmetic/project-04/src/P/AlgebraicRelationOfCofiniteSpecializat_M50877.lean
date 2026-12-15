import P.EtaleSolutionProductRatio_M72690
import P.ExistsUniversalSupportPolynomial_M87655
set_option autoImplicit false

namespace UniformPoints_1.ValuationTheory.W
open UniformBounds_1 ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set MvPolynomial
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

omit [Fintype σ] in
theorem induction_on_partial_derivatives {p : MvPolynomial σ k → Prop} (S : Set σ) (c : ∀ c ≠ 0, p (C c)) (d : ∀ P, ∀ j ∈ S, p (pderiv j P) → p P)
    (P : MvPolynomial σ k) (n : P ≠ 0) (s : ∀ j ∈ P.vars, j ∈ S) : p P := by
  induction e : P.totalDegree using Nat.strong_induction_on generalizing P with | _ r ih => ?_
  by_cases h : ∃ m ∈ P.support, m ≠ 0
  swap
  · have q : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with z
      · rw [z]
      · exact by_contra fun t => h ⟨m, mem_support_iff.2 t, Ne.symm z⟩
    rw [q] at n ⊢
    exact c _ fun z => n (by rw [z, map_zero])
  obtain ⟨m, hm, z⟩ := h
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 z
  have sp : ∀ m ∈ (pderiv j P).support, m + Finsupp.single j 1 ∈ P.support := fun m q =>
    mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv P m).symm.trans_ne (mem_support_iff.1 q)))
  have n' : pderiv j P ≠ 0 := ne_zero_iff.2 ⟨m - Finsupp.single j 1, by
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj)]
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)⟩
  refine d P j (s j ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩)) (ih _ ?_ _ n' (fun l q => ?_) rfl)
  · obtain ⟨a, ha, q⟩ := (pderiv j P).support.exists_mem_eq_sup (support_nonempty.2 n') fun s => s.sum fun _ e => e
    have := le_totalDegree (sp a ha)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← q, e] at this
    exact this
  · obtain ⟨a, ha, q⟩ := (mem_vars_iff_mem_support l).1 q
    refine s l ((mem_vars_iff_mem_support l).2 ⟨_, sp a ha, Finsupp.mem_support_iff.2 ?_⟩)
    have := Finsupp.mem_support_iff.1 q
    rw [Finsupp.add_apply]
    omega

omit [CharZero k] in
theorem derivation_eval_pderiv (D : σ → Derivation k K K) (y : σ → K) (j : σ) (P : MvPolynomial σ k) :
    eval_complexity_bound D (Function.update y j (aeval y P)) = aeval y (pderiv j P) * eval_complexity_bound D y := by
  rw [eval_complexity_bound, eval_complexity_bound, ← smul_eq_mul, ← Matrix.det_updateCol_sum _ j fun l => aeval y (pderiv l P)]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  by_cases h : b = j
  · subst h
    simp [ValuedFieldExtensions.value_direct_sum_ge_log_card]
  · simp [h]

omit [CharZero k] in
theorem algebraic_relation_of_cofinite_specializations (o : Over k O) {c : k} (n : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  ((O.valuation_le_one_iff _).2 (o c)).antisymm (by
    have := (O.valuation_le_one_iff _).2 (o c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 n)))] at this)

theorem valuation_eq_one_of_not_dvd_2 (o : Over k O) {e : ℕ} (n : e ≠ 0) : O.valuation (e : K) = 1 := by
  rw [← map_natCast (algebraMap k K)]
  exact algebraic_relation_of_cofinite_specializations o (Nat.cast_ne_zero.2 n)

theorem uniformizer_minimal_valuation_bound (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) {z : σ → K} {D : σ → Derivation k K K} (f : OrthogonalTripotentDecomposition z D) {v h : σ → K} {i : σ} {N : ℕ}
    (d : is_valuation_minimal k O v i) (u : siegel_uniformization_1 O (v i)) (hh : ∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) :
    O.valuation (eval_complexity_bound D h) ≤ O.valuation (eval_complexity_bound D v * ∏ j, h j) ∨
      ∃ (i₀ : σ) (y : σ → K), is_valuation_minimal k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q := by
  obtain ⟨-, E, even_coordinate_form, e, valuation_specialization_of_integral_generator⟩ := ValuationBasis.exists_map_of_projective_relations exists_homogeneous_of_bounded_polynomial aev_100 f d u
  obtain ⟨⟨-, o⟩, -, -, -, eta_100, -⟩ := dvd_of_frequently_pow_dvd k K f.fg σ O v i d
  choose a ε e1 e2 using fun j => ValuationBasis.analytic_ne_zero_neighborhood u N (h j) (hh j).2 ((O.valuation_le_one_iff _).2 (hh j).1)
  have p0 : 0 < O.valuation (v i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u.1)
  have eval_correspondence : ∀ j, O.valuation (h j) = O.valuation (v i) ^ a j := fun j => by rw [e2 j, map_mul, map_pow, e1, mul_one]
  have theta_conjugation_inverse_matrix : ∀ j, a j ≤ N := fun j => (pow_le_pow_iff_right_of_lt_one₀ p0 u.2.1).1 ((hh j).2.trans_eq (eval_correspondence j))
  have h0 : ∀ j, h j ≠ 0 := fun j => (Valuation.ne_zero_iff O.valuation).1 ((eval_correspondence j).trans_ne (pow_pos p0 _).ne')
  rw [e h, map_mul, map_mul]
  refine or_iff_not_imp_left.2 fun n => ?_
  replace n : ¬ O.valuation (eval_complexity_bound E h) ≤ O.valuation (∏ j, h j) := fun q => n (mul_le_mul_right q _)
  obtain ⟨i₀, a0⟩ : ∃ j, a j ≠ 0 := by_contra fun q => n (by
    have := (O.valuation_le_one_iff _).2 (ValuationBasis.homogeneous_gradient_estimate (D := E) h 1 fun b c => by simpa using valuation_specialization_of_integral_generator b _ (hh c).1)
    rw [map_prod, Finset.prod_eq_one fun j _ => by rw [eval_correspondence, not_not.1 fun t => q ⟨j, t⟩, pow_zero]]
    simpa using this)
  obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ : ∃ y : σ → K, y i₀ = h i₀ ∧ ∀ j ≠ i₀, y j = h j ^ a i₀ / h i₀ ^ a j :=
    ⟨Function.update (fun j => h j ^ a i₀ / h i₀ ^ a j) i₀ (h i₀), by simp, fun j q => by simp [q]⟩
  have valuation_bound_of_total_degree : ∀ j ≠ i₀, O.valuation (y j) = 1 := fun j q => by
    rw [mixed_anticommutator_eq_scaled_delta j q, map_div₀, map_pow, map_pow, eval_correspondence, eval_correspondence, ← pow_mul, ← pow_mul, mul_comm, div_self (pow_pos p0 _).ne']
  have self_adjoint_lie_projection_option : ∀ j, y j ∈ O := fun j => by
    by_cases q : j = i₀
    · rw [q, frame_residual]
      exact (hh _).1
    · exact (O.valuation_le_one_iff _).1 (valuation_bound_of_total_degree j q).le
  have exi_138 : ¬ O.valuation (eval_complexity_bound E y) ≤ O.valuation (h i₀) := fun q => n (by
    obtain ⟨s, s0, s1⟩ : ∃ s : σ → K, s i₀ = 1 ∧ ∀ j ≠ i₀, s j = y j * a i₀ / h j :=
      ⟨Function.update (fun j => y j * a i₀ / h j) i₀ 1, by simp, fun j q => by simp [q]⟩
    have t : eval_complexity_bound E y = (∏ j, s j) * eval_complexity_bound E h := by
      rw [eval_complexity_bound, eval_complexity_bound, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun a b => E a (h b)), ← Matrix.det_mul_column]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = i₀ then 0 else -(y j * a j / h i₀)) i₀ (ite_eq_left rfl) fun j b => ?_
      by_cases q : j = i₀
      · simp [q, frame_residual, s0]
      · have l : ∀ (c : K) (m : ℕ), c ≠ 0 → E b (c ^ m) = c ^ m * (m * E b c / c) := fun c m c0 => by
          rcases m with _ | m
          · simp
          · rw [Derivation.leibniz_pow]
            simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
            field_simp
        have := h0 j
        have := h0 i₀
        simp only [Matrix.transpose_apply, Matrix.of_apply, ite_eq_right q, s0, s1 j q, mixed_anticommutator_eq_scaled_delta j q, Derivation.leibniz_div, l _ _ (h0 _), smul_eq_mul]
        field_simp
        ring
    have t' : O.valuation (∏ j, s j) * O.valuation (∏ j, h j) = O.valuation (h i₀) := by
      rw [← map_mul, ← Finset.prod_mul_distrib, map_prod, Finset.prod_eq_single i₀ (fun j _ q => by
        rw [s1 j q, div_mul_cancel₀ _ (h0 j), map_mul, valuation_bound_of_total_degree j q, valuation_eq_one_of_not_dvd_2 o a0, one_mul]) (by simp), s0, one_mul]
    rw [t, map_mul, ← t'] at q
    exact le_of_mul_le_mul_left q (zero_lt_iff.2 (left_ne_zero_of_mul (t'.trans_ne ((Valuation.ne_zero_iff _).2 (h0 i₀))))))
  refine ⟨i₀, y, ⟨AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P q => by_contra fun t => ?_)
    d.1.cardinalMk_eq_trdeg.ge, ?_, fun P t q => ?_⟩, frame_residual, fun j q => ⟨_, theta_conjugation_inverse_matrix _, _, theta_conjugation_inverse_matrix _, mixed_anticommutator_eq_scaled_delta j q⟩⟩
  · refine induction_on_partial_derivatives (p := fun P => aeval y P ≠ 0) univ (fun c n => by simpa using n) (fun P j _ r t => exi_138 ?_) P t (fun _ _ => trivial) q
    have := derivation_eval_pderiv E y j P
    rw [t, eval_complexity_bound, Matrix.det_eq_zero_of_column_eq_zero j (by simp)] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left r, map_zero]
    exact zero_le
  · rw [frame_residual, eval_correspondence]
    exact pow_lt_one₀ p0.le u.2.1 a0
  · refine induction_on_partial_derivatives (p := fun P => O.valuation (aeval y P) = 1) {j | j ≠ i₀} (fun c n => by simpa using algebraic_relation_of_cofinite_specializations o n)
      (fun P j m r => by_contra fun t => exi_138 ?_) P t fun j m e => q (e ▸ m)
    have l : O.valuation (aeval y P) ≤ O.valuation (v i) := u.2.2 _ (lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (eval₂_mem (fun _ _ => o _) self_adjoint_lie_projection_option)) t)
    have := (eta_100 E even_coordinate_form (Function.update y j (aeval y P))).1
    rw [derivation_eval_pderiv, map_mul, map_mul, r, one_mul, Finset.prod_eq_mul i₀ j (Ne.symm m) (fun c _ q => by
      rw [Function.update_of_ne q.2, valuation_bound_of_total_degree c q.1]) (by simp) (by simp), Function.update_of_ne (Ne.symm m), Function.update_self, frame_residual] at this
    exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right l _)) p0

theorem differential_bound_of_height_bound (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (fg : extension_valuation_condition k K) {u : σ → K} {i : σ} (d : is_valuation_minimal k O u i) (δ : Derivation k K K)
    (exists_injective_matrix_extension : ∀ j ≠ i, δ (u j) ∈ O) : (∀ R : Subalgebra k K, IntermediateField.adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) →
      ∀ a ∈ O, δ a ∈ O) ∧ ∀ β ≠ (0 : K), O.valuation β < 1 → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c := by
  obtain ⟨⟨exists_monic_division_degree_bound, o⟩, -, -, valuation_of_transcendence_basis, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O u i d
  obtain ⟨π, un, fac⟩ := ValuedFieldExtensions.exists_universal_support_polynomial O
  obtain ⟨E, even_coordinate_form, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ _ (valuation_of_transcendence_basis π un).1).1
  have valuation_specialization_of_integral_generator : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine aev_100 k K fg σ O _ i (δ.restrictScalars ℤ) (valuation_of_transcendence_basis π un) (by rw [Function.update_self]; exact un) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · exact (δ.map_algebraMap c).symm ▸ O.zero_mem
    · change δ _ ∈ O
      by_cases n : j = i
      · rwa [n, Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have decode_assignment : E i π = 1 := by simpa using even_coordinate_form.dual i i
  have inverse_matrix_relations : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using even_coordinate_form.dual i j
  have sp : ∀ a ∈ O, ∃ b ∈ O, δ a - δ π * b ∈ O := fun y m => ⟨E i y, valuation_specialization_of_integral_generator _ (decode_assignment ▸ one_mem O) (fun j n => inverse_matrix_relations j n ▸ zero_mem O) y m,
    valuation_specialization_of_integral_generator (δ - δ π • E i) (by simp [decode_assignment, O.zero_mem]) (fun j n => by simpa [inverse_matrix_relations j n] using exists_injective_matrix_extension j n) y m⟩
  have eta_100 : ∀ (w : K) (e : ℕ), w ≠ 0 → δ (w * π ^ e) / (w * π ^ e) = δ w / w + e * (δ π / π) := fun w e wei_121 => by
    have := un.1
    rcases e with _ | e
    · simp
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
      field_simp
      ring
  have range_uncurry_const_singleton : ∀ {w : K}, O.valuation w = 1 → w ≠ 0 ∧ w ∈ O ∧ w⁻¹ ∈ O := fun h => ⟨(Valuation.ne_zero_iff _).1 (h.trans_ne one_ne_zero),
    (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  refine ⟨fun R top hR => valuation_specialization_of_integral_generator δ (ValuedFieldExtensions.exists_quartic_duplication_matrix un.1 un.2.1 fac (fun a m => (hR a m).1) ?_ δ (fun a m => (hR a m).2) sp) exists_injective_matrix_extension,
    fun β exi_122 evr_100 hb c => ?_⟩
  · simpa only [Algebra.adjoin_eq] using IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))
  obtain ⟨e, w, tez_100, rfl⟩ := fac β ((O.valuation_le_one_iff _).1 evr_100.le) exi_122
  obtain ⟨wei_121, h_mem_248, wi⟩ := range_uncurry_const_singleton tez_100
  have e0 : e ≠ 0 := by
    rintro rfl
    simp [tez_100] at evr_100
  obtain ⟨b, unit_subspace, q⟩ := sp w h_mem_248
  have t : O.valuation (e + π * (b * w⁻¹)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, valuation_eq_one_of_not_dvd_2 o e0]
    rw [valuation_eq_one_of_not_dvd_2 o e0, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mul_mem unit_subspace wi))).trans_lt un.2.1
  have place_valuation_subring : δ π / π ∈ O := by
    have := un.1
    have t0 := (range_uncurry_const_singleton t).1
    rw [eta_100 w e wei_121] at hb
    convert mul_mem (sub_mem hb (mul_mem q wi)) (range_uncurry_const_singleton t).2.2 using 1
    rw [eq_mul_inv_iff_mul_eq₀ t0]
    field_simp
    ring
  have h_loc_11427 := valuation_specialization_of_integral_generator δ (by simpa [un.1] using mul_mem place_valuation_subring ((O.valuation_le_one_iff _).1 un.2.1.le)) exists_injective_matrix_extension
  have l : ∀ c ∈ O, c ≠ 0 → δ c / c ∈ O := fun c m c0 => by
    obtain ⟨e, w, tez_100, rfl⟩ := fac c m c0
    rw [eta_100 w e (range_uncurry_const_singleton tez_100).1, div_eq_mul_inv]
    exact add_mem (mul_mem (h_loc_11427 w (range_uncurry_const_singleton tez_100).2.1) (range_uncurry_const_singleton tez_100).2.2) (mul_mem (natCast_mem O e) place_valuation_subring)
  by_cases c0 : c = 0
  · simp [c0]
  refine smod_iff_pow_dvd_sub.1 ((O.valuation_le_one_iff _).2 ((O.mem_or_inv_mem c).elim (l c · c0) fun m => ?_))
  simpa using (ValuationBasis.RationalMatrixFamilyBounds.exi_104 (r := 1) ⟨inv_ne_zero c0, by simpa using l _ m (inv_ne_zero c0)⟩ : ValuationBasis.RationalMatrixFamilyBounds O δ 1 c⁻¹⁻¹).2

end UniformPoints_1.ValuationTheory.W
