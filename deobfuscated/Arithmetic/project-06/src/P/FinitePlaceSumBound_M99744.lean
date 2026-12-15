module
public import P.ExistsAlgClosedValuationExtension_M00908

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace PrimeValuations.I
open H A
noncomputable section

theorem finite_place_sum_bound {p : ℕ} (hp : 37 ≤ p) {q : ℝ} (bracket_quadratic_form_le : 1 ≤ q) (qp : q ^ 2 ≤ p) (E : Finset ℕ) :
    q ^ 2 ≤ 2 * ∑ l ∈ ((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) \ E, log l + (2 * E.card + 10 * q) * log p := by
  have x1 : 1 ≤ q ^ 2 := one_le_pow₀ bracket_quadratic_form_le
  have h_le_8046 : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have t := Chebyshev.theta_ge' x1
  have l1 : 1 ≤ log p := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have a : log (q ^ 2) ≤ log p := log_le_log (by positivity) qp
  have b : log (q ^ 2 + 2) ≤ 2 * log p := by
    rw [show 2 * log p = log (p ^ 2) by simp]; exact log_le_log (by positivity) (by nlinarith)
  rw [sqrt_sq (by positivity), Chebyshev.theta, ← sum_inter_add_sum_sdiff _ E] at t
  have c := sum_le_card_nsmul (((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) ∩ E) (fun l => log l) (log p) fun l hl => by
    have := mem_Ioc.1 (mem_filter.1 (mem_inter.1 hl).1).1
    exact log_le_log (Nat.cast_pos.2 this.1) (((Nat.le_floor_iff (by positivity)).1 this.2).trans qp)
  have d := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (card_le_card
    (inter_subset_right (s₁ := (Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) (s₂ := E)))) (zero_le_one.trans l1)
  rw [nsmul_eq_mul] at c
  nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left a (zero_le_one.trans bracket_quadratic_form_le), mul_le_mul bracket_quadratic_form_le l1 zero_le_one (by positivity),
    mul_le_mul_of_nonneg_right bracket_quadratic_form_le (zero_le_one.trans l1)]

theorem local_valuation_transfer_of_bounds (hW : weierstrass_reduction_condition_6) (hE : Ext) (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) (Φ : projective_residue_value) (hR : valuation_subring_index_condition) (hG : rational_matrix_bound_3) : Moc_101 := by
  intro p _ K _ _ ι τ φ j hp hj S ce
  obtain ⟨T, _, Q, U, eq_zero_of_forall_lie_eq_zero, hU, local_orbit_comparison, hm⟩ := fiber_count_rigidity hE hC hI hp hj S ce
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := regular_representation_power φ
  have qp : exists_integral_regular_representation φ ^ 2 ≤ p := by rw [eva_104]; exact pow_le_pow_right₀ bracket_quadratic_form_le (by split_ifs <;> simp)
  have p0 := (Fact.out : p.Prime).pos
  choose cl σ hσ using hU
  have int : ∀ (κ : K →+* ℂ) x, IsIntegral ℚ (κ x) := fun κ x => (Algebra.IsIntegral.isIntegral x).map κ.toRatAlgHom
  have weighted_polynomial_degree : IsIntegral ℚ (modular_discriminant τ) := hj ▸ int ι j
  let bs := finBasis ℚ K
  obtain ⟨L, _, _, hL⟩ := field (Z := (⋃ κ : K →+* ℂ, Set.range (κ ∘ bs)) ∪ {prime_complex_parameter p} ∪ integral_matrix_candidates p τ ∪ (⋃ t, integral_matrix_candidates p (Q t).τ) ∪
      ⋃ l ∈ {l ≤ p | l.Prime}, ⋃ B, integral_matrix_candidates p (hecke_translate l B τ))
    (((((Set.finite_iUnion fun _ => Set.finite_range _).union (Set.finite_singleton _)).union (finite_integral_matrix_candidates _)).union
      (Set.finite_iUnion fun _ => finite_integral_matrix_candidates _)).union (((Set.finite_le_nat p).subset fun _ h => h.1).biUnion
        fun _ _ => Set.finite_iUnion fun _ => finite_integral_matrix_candidates _)) (by
    simp only [Set.mem_union, Set.mem_iUnion]
    rintro z ((((⟨κ, i, rfl⟩ | rfl) | h) | ⟨t, h⟩) | ⟨l, hl, B, h⟩)
    · exact int _ _
    · exact is_algebraic_of_mul_le_span_pow fun O _ => prime_complex_subring_mem (N := p) (Subring.subset_closure rfl)
    · exact integral_of_mem_matrix_candidates weighted_polynomial_degree z h
    · exact integral_of_mem_matrix_candidates (hσ t ▸ hj ▸ int ((σ t).toRingHom.comp ι) j) z h
    · exact integral_of_mem_matrix_candidates (is_algebraic_of_mul_le_span_pow fun O o => hecke_translate_discriminant_mem Φ hl.2 (o _ weighted_polynomial_degree) B) z h)
  have : NumberField L := {}
  let h_loc_17680 := algebraMap L ℂ
  have hL := hL.trans (show (L : Set ℂ) ⊆ h_loc_17680.fieldRange from fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.singleton_subset_iff] at hL
  obtain ⟨⟨⟨⟨h_loc_15430, tendsto_inv_pow_at_top_zero⟩, r1⟩, r2⟩, add_le_mul_add_div⟩ := hL
  have em : ∀ κ : K →+* ℂ, ∃ f : K →+* L, ∀ x, h_loc_17680 (f x) = κ x := fun κ => ⟨κ.codRestrict L fun x => by
    rw [← bs.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨y, e⟩ := h_loc_15430 κ ⟨i, rfl⟩
    rw [map_rat_smul]
    exact L.smul_mem ((show (y : ℂ) = κ (bs i) from e) ▸ y.2), fun _ => rfl⟩
  clear_value h_loc_17680
  obtain ⟨f, hf⟩ := em ι
  choose g hg using fun t => em ((σ t).toRingHom.comp ι)
  have hj' : ∀ t, h_loc_17680 (g t j) = modular_discriminant (Q t).τ := fun t => by rw [hg, ← hσ, ← hj]; rfl
  have hh : ∀ (f : K →+* L) x, ht (f x) = ht x := fun f x => let _ := f.toAlgebra; height_algebra_map_1 x
  obtain ⟨e1, measure_estimate_of_continuous_graph, pl, -⟩ := hW L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ weighted_idempotent_presentation w := fun w => Int.cast_nonneg (by linarith [(e1 w).1])
  let _ := f.toAlgebra
  obtain ⟨group_action_of_lie_data, bounded_relation_complexity_of_section_coordinate⟩ := hR L K
  obtain ⟨E, block_matrix_complexity_bound, hle_121⟩ : ∃ E : Finset ℕ, E.card ≤ 5 * finrank ℚ K ∧ ∀ l ∉ E, l.Prime → ¬l ∣ 6 * p ∧
      ∀ t X, PrescribedLocalFactors X τ (Q t).τ → X.det ≠ l := by
    have : ∀ t, ∃ n : ℕ, ∀ (l : ℕ) X, l.Prime → PrescribedLocalFactors X τ (Q t).τ → X.det = l → l = n := fun t => by
      by_cases h : ∃ (l : ℕ) (X : matrix_degree_condition_1), l.Prime ∧ PrescribedLocalFactors X τ (Q t).τ ∧ X.det = l
      · obtain ⟨n, Y, a, b, c⟩ := h
        refine ⟨n, fun l X x y z => (Nat.prime_dvd_prime_iff_eq x a).1 (Int.natCast_dvd_natCast.1 ?_)⟩
        exact z ▸ c ▸ D.det_dvd_delta S.cm (D.hypersurface_equations_of_squarefree_det (z ▸ (Nat.prime_iff_prime_int.1 x).squarefree)) y b
      · exact ⟨0, fun l X x y z => absurd ⟨l, X, x, y, z⟩ h⟩
    choose n hn using this
    refine ⟨{2, 3, p} ∪ univ.image n, (card_union_le _ _).trans ((add_le_add card_le_three
      (card_image_le.trans eq_zero_of_forall_lie_eq_zero)).trans (by have := finrank_pos (R := ℚ) (M := K); omega)), fun l h hl => ?_⟩
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_or, not_exists] at h
    refine ⟨?_, fun t X a b => h.2 t (hn t l X hl a b).symm⟩
    rw [show 6 = 2 * 3 from rfl, hl.dvd_mul, hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl Fact.out,
      Nat.prime_dvd_prime_iff_eq hl Fact.out, Nat.prime_dvd_prime_iff_eq hl Fact.out]
    tauto
  have pr := finite_place_sum_bound hp bracket_quadratic_form_le qp E
  set Ps := ((Ioc 0 ⌊exists_integral_regular_representation φ ^ 2⌋₊).filter Nat.Prime) \ E with hPs
  set y := p ^ (4 - if φ.det = 0 then 3 else 2) with hy
  have ad_commutes_with_local_operators : ∀ l ∈ Ps, l.Prime ∧ l ∉ E ∧ l ≤ p ∧ l ^ 2 ≤ y := fun l h => by
    obtain ⟨a, b⟩ := mem_sdiff.1 h
    have c := (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.1 (mem_filter.1 a).1).2
    exact ⟨(mem_filter.1 a).2, b, Nat.cast_le.1 (c.trans qp), by
      exact_mod_cast (le_sqrt (by positivity) (by positivity)).1 (definable_formula_exists_arrays ▸ c)⟩
  have semiring_polynomial : {w : HeightOneSpectrum (𝓞 L) | F.exists_nonzero_twisted_power_sum w ∈ Ps}.Finite := (Ps.finite_toSet.biUnion fun l _ =>
    finite_order_support (l : L)).subset fun w h => Set.mem_biUnion h (show weighted_idempotent_presentation w ≠ 0 by linarith [(e1 w).1])
  have key : ∀ w : HeightOneSpectrum (𝓞 L), ∃ (s : T → Finset DifferentialGeneratingSystem) (k : DifferentialGeneratingSystem → ℕ),
      (∀ t, AffineRelationSystem p h_loc_17680 (f j) (g t j) (Q t) w (s t) k ∧ (F.exists_nonzero_twisted_power_sum w ∉ Ps → s t = ∅)) ∧ (F.exists_nonzero_twisted_power_sum w ∈ Ps ∧
      (∀ ρ, preserves_valuation_subring w ρ → ρ (f j) = f j) ∧ w.valuation L (f j) = 1 ∧ w.valuation L (f j - 1728) = 1 →
      (weighted_idempotent_presentation w : ℝ) ≤ ∑ t, ∑ R ∈ s t, (lo y (U t) τ R.τ * k R : ℝ)) := fun w => by
    refine (em' _).elim (fun h => ⟨fun _ => ∅, 0, fun t => by simp [AffineRelationSystem], fun z => absurd z h⟩) fun ⟨a, b, c, d⟩ => ?_
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := ad_commutes_with_local_operators _ a
    obtain ⟨t, s, k, ok, le⟩ := exists_alg_closed_valuation_extension hW hE hC Φ hp h_loc_17680 S.cm ((hf j).trans hj) hj' local_orbit_comparison w number_field_polynomial_data_2 (hle_121 _ dot_product_singleton_words m1).1 tendsto_inv_pow_at_top_zero r1 r2
      (add_le_mul_add_div _ ⟨ad_cube_apply_eq_ad_apply, m1⟩) (hle_121 _ dot_product_singleton_words m1).2 b c d
    refine ⟨Function.update (fun _ => ∅) t s, k, fun t' => ⟨?_, fun z => absurd a z⟩, fun _ => le.trans
      (le_of_eq_of_le ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ t)))⟩
    · rcases eq_or_ne t' t with rfl | n
      · rwa [Function.update_self]
      · simp [n, AffineRelationSystem]
    · rw [Function.update_self]
  choose s k ok le using key
  have G := fun t => hG p _ y (U t) hp (Nat.one_le_pow _ _ p0) le_rfl (cl t) L h_loc_17680 τ (Q t) _ _ ((hf j).trans hj) (hj' t) S.cm
    (D.discriminant_conjugation_preserves_non_cm hC S.cm (hσ t)) (fun w => s w t) k fun w => (ok w t).1
  have evaluate_relation_family : ∀ t, (fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ)).support.Finite := fun t =>
    semiring_polynomial.subset fun w h => by_contra fun z => h (by simp [(ok w t).2 z])
  let b : Fin 5 → HeightOneSpectrum (𝓞 L) → ℝ := ![∑ t, fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ),
    fun w => if ∃ σ, preserves_valuation_subring w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x then weighted_idempotent_presentation w else 0,
    fun w => if finite_place_order w (f j) < 0 ∧ finite_place_order w (6 * p : L) = 0 then weighted_idempotent_presentation w else 0,
    fun w => max 0 (finite_place_order w (f j) : ℝ), fun w => max 0 (finite_place_order w (f (j - 1728)) : ℝ)]
  have fb : ∀ i ∈ univ, (b i).support.Finite := fun i _ => by
    fin_cases i
    · exact semiring_polynomial.subset fun w h => by_contra fun z => h (by simp [b, fun t => (ok w t).2 z])
    · exact group_action_of_lie_data.subset fun w h => by_contra fun z => h (ite_eq_right fun ⟨σ, a, x, c⟩ => z ⟨σ, a, fun e => c (by simp [e])⟩)
    · exact (finite_order_support (f j)).subset fun w h z => h (ite_eq_right fun c => c.1.ne z)
    · exact (finite_order_support (f j)).subset fun w h z => h (by simp [b, z])
    · exact (finite_order_support (f (j - 1728))).subset fun w h z => h (by simp [b, z, -map_sub])
  have exi_122 : ∀ w i, 0 ≤ b i w := fun w i => by
    have := e0 w
    fin_cases i <;> simp only [b, Fin.reduceFinMk, Matrix.cons_val, Finset.sum_apply] <;> positivity
  have main := F.frame_bound_mono (a := ∑ l ∈ Ps, fun w => if finite_place_order w (l : L) = 0 then 0 else (weighted_idempotent_presentation w : ℝ)) (b := ∑ i, b i)
    (fun w => by have := e0 w; rw [Finset.sum_apply]; positivity) (fun w => ?_)
    ((Set.finite_iUnion fun i => fb i (mem_univ i)).subset fun w h => by
      obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply w univ b).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨i, h⟩)
  · rw [paired_frame_bound_sum _ _ fb, paired_frame_bound_sum Ps _ fun l _ => (finite_order_support (l : L)).subset fun w h z => h (ite_eq_left z),
      sum_congr rfl fun l h => measure_estimate_of_continuous_graph l (ad_commutes_with_local_operators l h).1, Fin.sum_univ_five] at main
    simp only [b, Matrix.cons_val, paired_frame_bound_sum _ _ fun t _ => evaluate_relation_family t] at main
    have a1 := (positive_order_bound_le_height (f j)).trans_eq (hh f j)
    have a2 := ((positive_order_bound_le_height (f (j - 1728))).trans_eq (hh f _)).trans (height_sub_modular_constant_1 j)
    have a3 := pl K f p j
    have le_one_sub_inv_mul := sum_le_sum fun t (_ : t ∈ univ) => G t
    simp only [hh, pl, ← sum_mul, ← mul_sum] at le_one_sub_inv_mul
    have n1 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
    have power_growth_estimate_of_le_pow : 0 ≤ cont_diff_and_polynomial_of_linear_generators p j := div_nonneg (finsum_nonneg fun w => mul_nonneg (by
      have : (0 : ℝ) ≤ weighted_idempotent_presentation w := Int.cast_nonneg (by linarith [((hW K).1 w).1])
      beta_reduce; positivity) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
    have polynomial_bound_by_sixth_power : 0 ≤ field_height_constant K := div_nonneg (by rw [log_abs]; exact log_intCast_nonneg _) (Nat.cast_nonneg _)
    have l1 : 1 ≤ log p := by
      have : (37 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.2 hp
      exact (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_d9.le.trans (le_trans (by norm_num) this))
    have exi_119 : log p ≤ log p ^ 3 := le_self_pow₀ l1 (by simp)
    have d1 : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    have d2 : exists_integral_regular_representation φ ≤ exists_integral_regular_representation φ * √(finrank ℚ K) := le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 d1)
    have d3 : (E.card : ℝ) ≤ 5 * finrank ℚ K := by exact_mod_cast block_matrix_complexity_bound
    have exists_affine_fourth_power_repr := log_le_sub_one_of_pos (show (0 : ℝ) < 3456 by norm_num)
    rw [cont_diff_and_polynomial_of_linear_generators] at a3
    rw [mul_assoc]
    have c1 := mul_le_mul hm (show ht j + ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j + cont_diff_and_polynomial_of_linear_generators p j ≤ 2 * (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j) by
      linarith) (by linarith) (by linarith)
    have c2 := mul_le_mul (show 2 * E.card + 10 * exists_integral_regular_representation φ ≤ 10 * (finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K)) by linarith)
      (show log p ≤ ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j by linarith) (by linarith) (by linarith)
    have curve_point_vanishing_of_fiber_hypotheses := le_mul_of_one_le_left (show 0 ≤ ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j by linarith)
      (show 1 ≤ finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K) by linarith)
    rw [mul_assoc] at le_one_sub_inv_mul c2
    rw [mul_mul_mul_comm] at c1
    generalize (finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j) = Z at *
    linarith
  rw [Finset.sum_apply, Finset.sum_apply]
  have z : ∀ l ∈ Ps, l ≠ F.exists_nonzero_twisted_power_sum w → (if finite_place_order w (l : L) = 0 then 0 else (weighted_idempotent_presentation w : ℝ)) = 0 := fun l h n => ite_eq_left (by
    simp [finite_place_order, valuation_nat_cast_eq_one_of_base_mem_1 w fun d => n ((Nat.prime_dvd_prime_iff_eq (F.twisted_power_sum_prime w) (ad_commutes_with_local_operators l h).1).1 d).symm])
  by_cases a : F.exists_nonzero_twisted_power_sum w ∈ Ps
  swap
  · exact (sum_eq_zero fun l h => z l h fun e => a (e ▸ h)).trans_le (sum_nonneg fun i _ => exi_122 w i)
  rw [sum_eq_single_of_mem _ a z]
  suffices h : ∃ i, weighted_idempotent_presentation w ≤ b i w from h.elim fun i h => le_trans (by split_ifs; exacts [e0 w, le_rfl])
    (h.trans (single_le_sum (fun i _ => exi_122 w i) (mem_univ i)))
  by_cases c : ∃ σ, preserves_valuation_subring w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
  · exact ⟨1, (ite_eq_left c).ge⟩
  push Not at c
  have u : ∀ x : K, x ≠ 0 → w.valuation L (f x) < 1 → (weighted_idempotent_presentation w : ℝ) ≤ max 0 (finite_place_order w (f x) : ℝ) := fun x n h => by
    have := integral_series_of_derivative_unit w (fun σ a => c σ a x) h
    rw [valuation_eq_exp_neg_order ((map_ne_zero _).2 n), valuation_eq_exp_neg_order (Nat.cast_ne_zero.2 (F.twisted_power_sum_prime w).ne_zero), WithZero.exp_le_exp,
      neg_le_neg_iff] at this
    exact le_max_of_le_right (Int.cast_le.2 this)
  have eventually_eq_of_equal_invariants : j ≠ 0 := fun e => (cocycle_eval_ne_zero S.cm).1 (by rw [← hj, e, map_zero])
  have derivation_coordinate_eq_sum : j - 1728 ≠ 0 := fun e => (cocycle_eval_ne_zero S.cm).2 (by rw [← hj, sub_eq_zero.1 e, map_ofNat])
  rcases lt_trichotomy (w.valuation L (f j)) 1 with h | h | h
  · exact ⟨3, u j eventually_eq_of_equal_invariants h⟩
  · have e : f (j - 1728) = f j - 1728 := by rw [map_sub, map_ofNat]
    rcases (Valuation.map_sub_le _ h.le (show w.valuation L 1728 ≤ 1 from w.valuation_le_one 1728)).lt_or_eq with h' | h'
    · exact ⟨4, u _ derivation_coordinate_eq_sum (e ▸ h')⟩
    · exact ⟨0, (le w ⟨a, fun σ a => c σ a j, h, h'⟩).trans_eq (by simp only [b, Matrix.cons_val, Finset.sum_apply])⟩
  · refine ⟨2, (ite_eq_left ⟨?_, by simpa [finite_place_order] using congrArg WithZero.log (valuation_nat_cast_eq_one_of_base_mem_1 w (hle_121 _ (ad_commutes_with_local_operators _ a).2.1 (ad_commutes_with_local_operators _ a).1).1)⟩).ge⟩
    rwa [valuation_eq_exp_neg_order ((map_ne_zero _).2 eventually_eq_of_equal_invariants), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos] at h

end
end PrimeValuations.I
