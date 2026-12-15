import P.FinrankAdjoinLeCardOfGaloisLabels_M47853
import P.AevalPderivPolynomialAeval_M19077

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.ContinuousSubspaceActions
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem zero_set_constant_of_card_const {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem estimate_of_bounded_index (o : GradedGeneratorBounds ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((NumberFieldPolynomials_5.level_bound_mono l).trans (o.transfer_invariant_valuation_predicate.le T))
theorem sq_le_sum_norm_pow_sq (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := estimate_of_bounded_index o (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (j := 0) p q)
theorem scaled_from_cols_weight_le (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) (p : x ≤ T) : x + 1 ≤ F^[1] T := estimate_of_bounded_index o (NumberFieldPolynomials_5.ad b (j := 0) p (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num)))

theorem bound_of_adjoint_spectral_condition (cmp : general_type_finite_sup_condition) (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) {h : V a → V k} {β : V a → V r} (p : MinimalPole ζ T ρ h) (q : MinimalPole ζ T ρ β) (i : Fin k) :
    MinimalPole ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.chain_of_injective_reindexing (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def PairedRepresentationBounds (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ BoundedMatrixComparison 1000 a, (exi_113 P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ BoundedMatrixComparison 1000 a, (exi_113 P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def RationalSymplecticTransport (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ BoundedMatrixComparison ρ a, exi_113 P (β x) = 0) ∨
  ((∀ x ∈ BoundedMatrixComparison ρ a, ∀ Y, (exi_113 P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ BoundedMatrixComparison ρ a, (exi_113 P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ BoundedMatrixComparison ρ a, (exi_113 P (β x)).eval (h x i) ≠ 0)

theorem symplectic_transport_of_valuation (cmp : general_type_finite_sup_condition) (fb : analytic_continuation_hypothesis_1) (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) {β : V a → V r} {h : V a → V k} (c : OppositeUnipotentFactorization ζ T 1000 β) (l : MinimalPole ζ T 1000 h)
    (inj : ∀ x ∈ BoundedMatrixComparison 1000 a, Function.Injective (h x)) (H : RationalSymplecticTransport 1000 𝒮 β h) :
    AuxiliaryPolynomialBounds ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' GeneratedFunctionAlgebra a} (PairedRepresentationBounds 𝒮) := by
  have evr_100 := o.exi_138 b 60
  have blm_100 := o.exi_138 evr_100 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [iterate_mono_index_input, iterate_mono_index_input]
  have indicator_transform_at_six := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := PairedRepresentationBounds 𝒮) fun a' ψ h_loc_12373 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o evr_100 _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ h_loc_12373.1.chart_comparison_of_graded_generators fun w m => (q w m).1
      have exists_square_decomposition_of_quartic := bound_of_adjoint_spectral_condition cmp o blm_100 (h_loc_12373.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at exists_square_decomposition_of_quartic
      refine ⟨⟨exists_square_decomposition_of_quartic, fun w m => (coordinate_condition_iff_derivative_injective (exists_square_decomposition_of_quartic.ana_103 w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (coordinate_condition_iff_derivative_injective (h_loc_12373.1.ana_103 w m).differentiableAt).1 (h_loc_12373.2 w m) v fun j => ?_
        have dt := (h_loc_12373.1.chart_comparison_of_graded_generators.ana_103 w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.ana_103 _ (q w m).1).differentiableAt dt]
          exact funext fun i => (fderiv_apply_coordinate_1 (l1.ana_103 w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (fderiv_apply_coordinate_1 dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, AuxiliaryPolynomialBounds ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' GeneratedFunctionAlgebra a) (PairedRepresentationBounds 𝒮) := fun i => by
    have exists_square_decomposition_of_quartic := (bound_of_adjoint_spectral_condition cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine AuxiliaryPolynomialBounds.tendsto_of_flat_valuation_transfer ⟨exists_square_decomposition_of_quartic, fun w m => (coordinate_condition_iff_derivative_injective (exists_square_decomposition_of_quartic.ana_103 w m).differentiableAt).2 fun v z =>
      (coordinate_condition_iff_derivative_injective (c.1.ana_103 w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.exi_138 b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine AuxiliaryPolynomialBounds.auxiliary_bounds_of_cover (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ GeneratedFunctionAlgebra a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' GeneratedFunctionAlgebra a)
    (fun i => by cases i; exacts [indicator_transform_at_six, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (sq_le_sum_norm_pow_sq o (o.exi_138 b 68) ((scaled_from_cols_weight_le o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_mono_index_input F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem mono_diagonal_eq_pow (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem exists_quartic_duplication_matrix (cmp : general_type_finite_sup_condition) (ref : maps_to_and_image_diameter_bound) (ord : even_theta_compatibility) (polynomial_relation_of_integral : analytic_regularity_1) (fb : analytic_continuation_hypothesis_1) (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) {φ : V a → V r} (c : OppositeUnipotentFactorization ζ T 1000 φ)
    (trace_mul_nilpotent_eq_zero : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (exi_113 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, complex_polynomial_condition_2 ζ T₀ (∏ P ∈ 𝒬, P))
    (algebraic_relation_of_cofinite_specializations : ∀ Q, complex_polynomial_condition_2 ζ T₀ Q → ∀ x ∈ BoundedMatrixComparison 1000 a, ∀ x' ∈ BoundedMatrixComparison 1000 a, (exi_113 Q (φ x)).degree = (exi_113 Q (φ x')).degree ∧
      (exi_113 Q (φ x)).roots.toFinset.card = (exi_113 Q (φ x')).roots.toFinset.card) :
    AuxiliaryPolynomialBounds ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' GeneratedFunctionAlgebra a} (PairedRepresentationBounds 𝒮) := by
  have map_zeta_ratio_inv_action : ∀ P ∈ 𝒮, complex_polynomial_condition_2 ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have ist_101 : (1 : V a) ∈ GeneratedFunctionAlgebra a := fun j => by simp
  have m1 : (1 : V a) ∈ BoundedMatrixComparison 1000 a := generated_algebra_subset_bounded_comparison (by norm_num) ist_101
  have adjoint_relation_of_local_coordinates : T₀ ≤ T := (Nat.self_le_factorial _).trans trace_mul_nilpotent_eq_zero
  have derivation_pairing : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, coordinate_pairing⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => exi_113 P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := coordinate_pairing ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ BoundedMatrixComparison 1000 a, P ∈ 𝒬 ↔ exi_113 P (φ x) ≠ 0 := fun P m x homogeneous_relation_matrix => by
    rw [coordinate_pairing, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (algebraic_relation_of_cofinite_specializations P (map_zeta_ratio_inv_action P m) 1 m1 x homogeneous_relation_matrix).1]
  have sum_range_mul_projector : ∀ p, exi_113 (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, exi_113 P p := fun p => map_prod (aeval _) _ _
  have matrix_rat_cast := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at sum_range_mul_projector matrix_rat_cast
  have entry_condition : exi_113 Q (φ 1) ≠ 0 := by rw [sum_range_mul_projector]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have polynomial_bound_transform : (exi_113 Q (φ 1)).natDegree ≤ T₀ := (nat_degree_specialize_le_total_degree _ _).trans matrix_rat_cast.finrank_adjoin_le_card_of_galois_labels
  have trace_ad_mul_ad_eq_dot_product : (exi_113 Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (polynomial_bound_transform.trans adjoint_relation_of_local_coordinates)
  have theta_relation_value := Polynomial.degree_eq_natDegree entry_condition
  generalize (exi_113 Q (φ 1)).natDegree = d at polynomial_bound_transform theta_relation_value
  have coordinate_not_mem : d.factorial ≤ T := (Nat.factorial_le polynomial_bound_transform).trans trace_mul_nilpotent_eq_zero
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have weighted_product_pos_and_bound : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le coordinate_not_mem).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, ana_103, hh⟩ := polynomial_relation_of_integral a d _ (1 + 1 / T) (fun x => exi_113 Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [coeff_specialize_option]
      exact analytic_at_mv_polynomial_eval_of_coords (analyticAt_pi_iff.1 (c.1.ana_103 x (bounded_matrix_comparison_mono_1 weighted_product_pos_and_bound m))) _)
    fun x m => ⟨(algebraic_relation_of_cofinite_specializations Q matrix_rat_cast x (bounded_matrix_comparison_mono_1 weighted_product_pos_and_bound m) 1 m1).1.trans theta_relation_value, (algebraic_relation_of_cofinite_specializations Q matrix_rat_cast x (bounded_matrix_comparison_mono_1 weighted_product_pos_and_bound m) 1 m1).2⟩
  have period_growth := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [coordinate_not_mem, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (mono_diagonal_eq_pow d.factorial)] at period_growth
  have h_loc_15945 : Set.MapsTo (fun w : V a => w ^ d.factorial) (BoundedMatrixComparison (1 + 1 / T) a) (BoundedMatrixComparison 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le weighted_product_pos_and_bound⟩
  have evr_100 := o.exi_138 b 1
  have auxiliary_height_bound := o.exi_138 evr_100 4
  have assemble_block_matrix := o.exi_138 auxiliary_height_bound 4
  have curve_point_bound_of_auxiliary_bounds := c.comp period_growth h_loc_15945 ((cmp _ ζ F _ o evr_100 _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ period_growth.1 h_loc_15945)
  have weierstrass_invariants_and_torsion_mem : ∀ P ∈ 𝒬, ∀ w ∈ BoundedMatrixComparison (1 + 1 / T) a, ∀ Y, (exi_113 P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w monodromy_sup Y z =>
    ((hh w monodromy_sup).2 Y).1 (by rw [sum_range_mul_projector, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ BoundedMatrixComparison (1 + 1 / T) a, (exi_113 P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ BoundedMatrixComparison (1 + 1 / T) a, (exi_113 P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ BoundedMatrixComparison (1 + 1 / T) a, (Finset.univ.filter fun i => (exi_113 P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (exi_113 P (φ (w ^ d.factorial))).roots.toFinset.card := fun w monodromy_sup => by
      rw [← Finset.card_image_of_injective _ (hh w monodromy_sup).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (h_loc_15945 monodromy_sup)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (weierstrass_invariants_and_torsion_mem P m w monodromy_sup Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine zero_set_constant_of_card_const is_preconnected_matrix_comparison (g := fun i w => (exi_113 P (φ (w ^ d.factorial))).eval (h w i)) (fun i w monodromy_sup => ?_) fun w monodromy_sup w' h_arg_6387 =>
      (e w monodromy_sup).trans ((algebraic_relation_of_cofinite_specializations P (map_zeta_ratio_inv_action P (sub m)) _ (h_loc_15945 monodromy_sup) _ (h_loc_15945 h_arg_6387)).2.trans (e w' h_arg_6387).symm)
    simp only [eval_option_specialization_2]
    refine (analytic_at_mv_polynomial_eval_of_coords (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (ana_103 w monodromy_sup) i, analyticAt_pi_iff.1 (curve_point_bound_of_auxiliary_bounds.1.ana_103 w monodromy_sup) _]
  have cont_diff_at_smul_fderiv_apply : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ BoundedMatrixComparison (1 + 1 / T) a, (exi_113 P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (exi_113 P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ BoundedMatrixComparison (1 + 1 / T) a := generated_algebra_subset_bounded_comparison r1 ist_101
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [sum_range_mul_projector, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, exi_136⟩ := (𝒬.filter fun P => (exi_113 P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (exi_113 P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (h_loc_15945 m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (h_loc_15945 m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((derivative_specialization_eq_pderiv _ _).trans e))
    refine ⟨P, sub m, fun w monodromy_sup => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w monodromy_sup, ?_⟩⟩
    rw [derivative_specialization_eq_pderiv]
    refine (co _ m' i).resolve_left (fun q => ?_) w monodromy_sup
    have := exi_136 _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← derivative_specialization_eq_pderiv] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P ad_commutes_with_local_operators hP using cont_diff_at_smul_fderiv_apply
  have h_loc_20248 : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have polynomial_continuity_2 := (cmp _ ζ F _ o auxiliary_height_bound _ _ _ _ curve_point_bound_of_auxiliary_bounds.1).2.2.2.2 _ (trace_ad_mul_ad_eq_dot_product.trans h_loc_20248) h P ana_103 fun i => ⟨(map_zeta_ratio_inv_action _ (ad_commutes_with_local_operators i)).mono (adjoint_relation_of_local_coordinates.trans h_loc_20248), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, local_orbit_comparison⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [iterate_mono_index_input, iterate_mono_index_input, iterate_mono_index_input, iterate_mono_index_input]
  refine AuxiliaryPolynomialBounds.auxiliary_bounds_of_cover (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' GeneratedFunctionAlgebra (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨h_loc_12373, h_arg_783, -⟩ := hψ i
    have h_loc_24435 := h_loc_12373.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine symplectic_transport_of_valuation cmp fb o (o.exi_138 assemble_block_matrix 4) (curve_point_bound_of_auxiliary_bounds.comp h_loc_12373 h_arg_783 ((cmp _ ζ F _ o assemble_block_matrix _ _ _ _ (curve_point_bound_of_auxiliary_bounds.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ h_loc_24435 h_arg_783))
      ((cmp _ ζ F _ o assemble_block_matrix _ _ _ _ polynomial_continuity_2).2.2.1 _ _ _ h_loc_24435 h_arg_783) (fun x m => (hh _ (h_arg_783 m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x homogeneous_relation_matrix => weierstrass_invariants_and_torsion_mem P q _ (h_arg_783 homogeneous_relation_matrix), fun j => (co P q j).imp (fun z x homogeneous_relation_matrix => z _ (h_arg_783 homogeneous_relation_matrix)) fun z x homogeneous_relation_matrix => z _ (h_arg_783 homogeneous_relation_matrix)⟩
    · exact .inl fun x homogeneous_relation_matrix => not_not.1 fun z => q ((nz P m _ (h_loc_15945 (h_arg_783 homogeneous_relation_matrix))).2 z)
  · rw [Fintype.card_fin]
    exact (sq_le_sum_norm_pow_sq o (o.exi_138 b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_mono_index_input F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := local_orbit_comparison w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem pro_100 (o : GradedGeneratorBounds ζ F) (b : ContainsSpecialLinear_1 T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, complex_polynomial_condition_2 ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (exi_113 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, complex_polynomial_condition_2 ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have evr_100 := o.exi_138 b 1
  have u := o.le 1 T
  have r1 := scaled_from_cols_weight_le o b l
  have hL : ∀ j ≤ T, AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter evr_100 (AckermannBounds_1.special_linear_small_rank evr_100) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic evr_100 (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := exists_finset_bounded_polynomials_3 (ζ := ζ) (κ := Option (Fin r)) (NumberFieldPolynomials_5.exi_138 evr_100 (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact NumberFieldPolynomials_5.ad evr_100 (NumberFieldPolynomials_5.polynomial_sum_range_bound (o.valuation_map_le_one_of_mem 0 T)) (NumberFieldPolynomials_5.polynomial_sum_range_bound r1))
  rw [NumberFieldPolynomials_5.iterate_bound_add] at cS
  have mk : ∀ P, (∃ j ≤ T, lie_functional_bound ζ T (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (exi_113 P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, lie_functional_bound ζ T (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (exi_113 P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.residue_factors_through_zmod (NumberFieldPolynomials_5.polynomial_sum_range_bound u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.lie_functional_bound_iterate o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (nat_degree_specialize_le_total_degree _ p).trans z.finrank_adjoin_le_card_of_galois_labels⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.bounded_of_pderiv_relations none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (exi_113 P p')
    rw [← derivative_specialization_eq_pderiv]
    omega
  · have z := lie_functional_bound.witt_filtration_finset_prod (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (iterate_mono_index_input F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.residue_factors_through_zmod ((estimate_of_bounded_index o (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter evr_100 n (NumberFieldPolynomials_5.polynomial_sum_range_bound u))).trans e) ((estimate_of_bounded_index o (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic evr_100 (NumberFieldPolynomials_5.up le_rfl) n)).trans e)

theorem con_101 (cmp : general_type_finite_sup_condition) (ref : maps_to_and_image_diameter_bound) (ord : even_theta_compatibility) (proj_comp_smul_add : integrability_condition) (polynomial_relation_of_integral : analytic_regularity_1) (fb : analytic_continuation_hypothesis_1) : saturated_subfield_valuation_obstruction := fun s ζ F R R₁ r o b l u commuting_span_involution_bound => by
  obtain ⟨𝒮, h1, h2, h3⟩ := pro_100 o b l
  have def_100 := o.exi_138 b 3
  have evr_100 : ContainsSpecialLinear_1 R₁ := le_trans (o.exi_138 b 5) u
  have trace_mul_nilpotent_eq_zero : (F^[3] R).factorial ≤ R₁ := ((estimate_of_bounded_index o (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero def_100 (j := 0) le_rfl)).trans_eq (iterate_mono_index_input F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine commuting_span_involution_bound.is_homogeneous_bind_bihomogeneous (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((sq_le_sum_norm_pow_sq o (o.exi_138 evr_100 83) (o.le 83 R₁) le_rfl).trans_eq (iterate_mono_index_input F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (exists_quartic_duplication_matrix cmp ref ord polynomial_relation_of_integral fb o evr_100 c trace_mul_nilpotent_eq_zero h2 h3 fun Q z x m x' m' => proj_comp_smul_add _ ζ F _ o def_100 r (l.trans (o.le 3 R)) Q z _ _ fun P block_witt_lift => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [iterate_mono_index_input] at block_witt_lift
    exact (q P block_witt_lift).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (exi_113 (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [eval_option_specialization_2, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem one_le_valuation_of_integral_ratios (st : saturated_subfield_valuation_obstruction) : analytic_polynomial_system_condition := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (AuxiliaryPolynomialBounds.tendsto_of_flat_valuation_transfer (φ := id) (Q := theta_family_condition ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.exi_138 b 5) (l'.trans (o.le 5 R)))
    rwa [iterate_mono_index_input, iterate_mono_index_input, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.ContinuousSubspaceActions
