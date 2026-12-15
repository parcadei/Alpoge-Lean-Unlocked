module
public import P.Sized_M75717

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : Bounded_1 a p) :
    Bounded_1 b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem bounded_weighted_component_1 {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded_1 b p) (d : ℕ) : Bounded_1 b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem weighted_component_mem_span_1 {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem weighted_component_mul_homogeneous {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem weighted_generator_family_estimate {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B : ℕ} (hP : WeightedGeneratorSizeBound P s) (hsB : s ≤ B) (hlo_168 : polynomial_level_condition g M)
    (f : Fin B → MvPolynomial P.sta_100 ℤ)
    (hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.weighted_norm_mul_le e)
    (h_exists_135 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (h_le_6269 : ∀ f, Bounded_1 B (W f)) (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    (h_loc_20842 : ∀ E, Bounded_1 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n))
    (h_le_3899 : ∀ k, Bounded_1 B (ch k))
    (h_loc_9690 : ∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g))
    (h_loc_17854 : ∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2))
    (h_le_8577 : ∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g))
    (x : P.sta_100 → ℂ) (hx : ∀ F ∈ P.valuation_approximation_of_dedekind, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → Der_100 g M} (eva_108 : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → Der_100 g M) (complexity_select_option : frame_monomial_indices P fr' → Fin B)
      (h : MvPolynomial P.sta_100 ℤ), W fr' ∉ P.valuation_approximation_of_dedekind ∧ D E' ∉ P.valuation_approximation_of_dedekind ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      Bounded_1 (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ complexity_select_option))) ∧
      aeval x (h * (Matrix.of fun i j : frame_monomial_indices P fr' => pderiv (j : P.sta_100) (f (complexity_select_option i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, trace_bound_of_entry_bounds, -, -, h_loc_1568, -⟩ := hlo_168
  obtain ⟨a, m, exists_chart_for_parameter_fiber, eqn, Δ, ha, h_mem_1469, -, h_arg_1727, hlo_136, hdvd, h_loc_7723, -⟩ :=
    P.exists_affine_ratio_cover hfin trace_bound_of_entry_bounds h_loc_1568 hc W h_loc_9690 hW D h_loc_17854 hD ch h_le_8577 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    have hle : P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (szp_100 β)
    have hmem := Ideal.radical_mono hle (h_loc_7723 k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact eva_108 h0
  change ∀ α, (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 =>
    pderiv (j : P.sta_100) (eqn α i)).det ∣ Δ α at h_arg_1727
  obtain ⟨h_loc_21245, h_loc_5176, h_arg_12059⟩ := hdvd α
  have height_bound_prod : aeval x (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) h_arg_12059
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have h_loc_2247 : aeval x (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 =>
      pderiv (j : P.sta_100) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (h_arg_1727 α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose definable_formula_forall_of_reindex hai using fun i : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => h_exists_135 (eqn α i) (h_mem_1469 α i)
  set A := ∑ i, definable_formula_forall_of_reindex i with h_arg_14139
  set K : MvPolynomial P.sta_100 ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.sta_100 ℤ) with h_loc_10744
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 → MvPolynomial P.sta_100 ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - definable_formula_forall_of_reindex i) * B ! ^ definable_formula_forall_of_reindex i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.valuation_approximation_of_dedekind := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have h_mem_1879 : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hlo_136 α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.sta_100) (p : MvPolynomial P.sta_100 ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have h_ne_zero_1122 : (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (e i)).det =
      K ^ card (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1) *
        (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (eqn α i)).det := by
    have : (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have h_loc_84 : polynomial_chart_condition_at_point (Ideal.span (Set.range f)) (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1) e (K * Δ α) x := by
    refine ⟨he, h_mem_1879, ?_⟩
    rw [h_ne_zero_1122, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) h_loc_2247)
  have h_loc_8869 : card P.sta_100 ≤ B := by
    obtain ⟨τ, _, y, hy, extended_function_family⟩ := hP.sized
    have := extended_function_family.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.sta_100 + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨complexity_select_option, h, h_loc_13043, -, h_arg_3801, h_arg_9826⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.sta_100 + B) P.sta_100 (Fin B) f
    (frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1) x (by simp) (fun j => effective_form_bound_mono (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, h_loc_84⟩
  have h_loc_16671 : Bounded_1 (G^[2] B) h := effective_form_bound_mono (hG.1 hgB) h_loc_13043
  rw [map_mul] at h_arg_9826
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul h_arg_9826
  have hdx := right_ne_zero_of_mul h_arg_9826
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.weighted_norm_mul_le d h) ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.weighted_norm_mul_le h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => szp_100 d
  have hfh : ∀ i, ∃ n, ((f ∘ complexity_select_option) i).IsWeightedHomogeneous P.weighted_norm_mul_le n := fun i => (hf (complexity_select_option i)).2.2
  refine ⟨(exists_chart_for_parameter_fiber α).1, (exists_chart_for_parameter_fiber α).2.1, (exists_chart_for_parameter_fiber α).2.2, complexity_select_option, weightedHomogeneousComponent P.weighted_norm_mul_le d h, h_loc_21245, h_loc_5176,
    height_bound_prod, bounded_weighted_component_1 _ h_loc_16671 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.weighted_norm_mul_le F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := weighted_component_mem_span_1 P.weighted_norm_mul_le f (fun j => (hf j).2.2) hF n
    have hmem := weighted_component_mem_span_1 P.weighted_norm_mul_le (f ∘ complexity_select_option) hfh (h_arg_3801 _ hFn) (d + n)
    rwa [weighted_component_mul_homogeneous P.weighted_norm_mul_le h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end w_arith.AbelianHeights_1.PolynomialRelations_11
