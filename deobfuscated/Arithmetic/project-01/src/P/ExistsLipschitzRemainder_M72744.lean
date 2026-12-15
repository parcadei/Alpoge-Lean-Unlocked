import P.ReducedGramCoordinateBound_M40319
import P.ExistsUpperTriangularFactor_M33189
import P.HomogeneousRelationOfDenseMultiples_M66880
import P.ComplexCoordinateConditionComp_M23374
import P.ExistsCountableCompatibleExtension_M00954
import P.ScaledBallMeanLeIntegral_M52004

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Height Module

def galois_matrix_bound (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + polynomial_level_bound g (2 * k * (d * N ^ 2)) + g

def galois_matrix_bound_2 (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1) + n * n) * (d * N ^ 2)

def galois_matrix_bound_1 (g d n c s : ℕ) : ℕ := d * ((alternating_expansion_bound n * d + 1) * (c + (g + 1) * (3 * d * alternating_expansion_integral_degree_bound d)) +
  alternating_expansion_bound n * ((4 ^ g + 1) * d + d * alternating_expansion_integral_degree_bound d + 1) + s) + ((4 ^ g + 1) * d + d * alternating_expansion_integral_degree_bound d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem ComplexTorusAction.valuation_subrings_agree_at.galois_matrix_factorization_bound (pow_dvd_of_mem_sup_span : NumberFieldPolynomials_2.degree_coefficient_bounds e C) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : ComplexTorusAction g k ⊤} (sep : X.valuation_subrings_agree_at r) (r₀ : r ≠ 0) (hd : d = integral_degree_bound_7 g k N)
    (hn : n = galois_matrix_bound g k N d) (hr : (galois_matrix_bound_2 e N d n).factorial ∣ r) : X.nor_100.encard ≤ ((2 * 3 ^ galois_matrix_bound_1 g d n c
      (∑ m ∈ Finset.range (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.exists_bounded_phased_congruence_family N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := exists_bounded_trace_dual_system L
  have hF : alternating_expansion_integral_degree_bound (finrank ℚ L) ≤ alternating_expansion_integral_degree_bound d := by
    unfold alternating_expansion_integral_degree_bound
    gcongr
  choose a ha using fun m : X.nor_100 => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : is_etale_polynomial_presentation i (p b hb) (exi_109 N X.Ω ((N : ℝ) • chain_of_injective_reindexing b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.gram_form_ones_eq_zero · (chain_of_injective_reindexing b))).symm.trans h.2⟩
  have ne (b : auxiliary_index_type (Fin g)) (hb : (b : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100) (s) : ∃ l, D.form s l (chain_of_injective_reindexing b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', infinite_place_bounds_1, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (normalized_point_ne_zero X.exi_130 even N₀ ((N : ℝ) • chain_of_injective_reindexing b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinite_place_bounds_1 fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100 := fun σ => map_zero _
  have hy : is_etale_polynomial_presentation i (p 0 zero) (theta_coefficient N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [generic_point_eq_orbit_eval X.exi_130, show chain_of_injective_reindexing (0 : auxiliary_index_type (Fin g)) = 0 by ext <;> simp [chain_of_injective_reindexing]]
    simp [trdeg_of_independent_coordinate_polynomials, theta_coefficient, sym, AdjointGeneratingTriple.ex_zero_2]
  choose J blo_104 using ne 0 zero
  have hE := D.period_function_prod_1 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => blo_104 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_period_condition δ
  have mem (m : X.nor_100) : (a m : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100 := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_relation_witnesses, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, galois_matrix_bound, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (galois_product_coefficient δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * alternating_expansion_integral_degree_bound d : ℕ) := by
    have h₁ := frame.log_height_galois_product_le (p b hb)
    have h₂ := etale_theta_presentation X.exi_130 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
      obtain ⟨l, hl⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 hm
      exact_mod_cast AdjointGeneratingTriple.cartier_image_smul (a := chain_of_injective_reindexing b) ⟨m, l, m₀, .trans (by ext <;> simp [chain_of_injective_reindexing]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := homogeneous_kernel_bound pow_dvd_of_mem_sup_span (n := n) (r := alternating_expansion_bound n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => augmented_derivative_matrix_2 (D.trace δ) x) (ComplexTorusAction.coordinate_condition_of_period_support theta hE E₀ hS)
    (fun j Q hQ z x => sum_pderiv_mul_augmented_eq_zero (fun l => (theta l).1) hQ
      (ComplexTorusAction.homogeneous_eval_zero theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.exists_nonzero_augmented_determinant frame N₀ even x.2)
    (fun f => (ComplexTorusAction.exists_homogeneous_vanishing_polynomial theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, galois_matrix_bound]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold polynomial_level_bound
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : auxiliary_index_type (Fin g) // (b : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100} => ⟨chain_of_injective_reindexing b, ne b b.2⟩)
    (fun b => D.trace_etale_presentation δ (hp b b.2))
    (fun j hj Q hQ z x => sep.hom_103 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * alternating_expansion_integral_degree_bound d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.etale_alternating_expansion frame N₀ even local_exponent_sum_sub_correction hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (encard_le_of_height_and_torsion (X.torsion_encard_le (mul_ne_zero X.ne_zero N₀))
    (x := fun m => galois_product_coefficient δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_etale_presentation δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.exists_nonzero_augmented_determinant frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [galois_matrix_bound_1, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_etale_presentation δ (hp _ (mem m))
    obtain ⟨κ', infinite_place_bounds_1, hκ'⟩ := D.trace_etale_presentation δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.exi_124 frame (ne _ (mem m)) (z := κ * z / κ') (a' := chain_of_injective_reindexing (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := generic_points_differ_by_lattice_vector X.exi_130 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (IntegralPolynomials_4.mem_adjoint_representation_iff.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [chain_of_injective_reindexing, mul_sub]

private theorem exists_lipschitz_remainder (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (by fun_prop) (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (le_sum_range_of_le (fun k => f (g, k)) (by omega)).trans (le_sum_range_of_le
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem effective_density_of_rational_matrix_bound (local_exponent_sum_sub_correction : rational_matrix_bound_3) : number_field_descent_condition_19 := by
  intro e C pow_dvd_of_mem_sup_span
  obtain ⟨c, hc, local_exponent_sum_sub_correction⟩ := local_exponent_sum_sub_correction
  obtain ⟨N, hN, lie_adjoint_matrix⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * matrix_dimension_bound_1 x.1 :=
    ⟨_, by unfold matrix_dimension_bound_1; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, exists_valuation_witnesses⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = integral_degree_bound_7 x.1 x.2 (N x) :=
    ⟨_, by unfold integral_degree_bound_7; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = galois_matrix_bound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold galois_matrix_bound polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := exists_lipschitz_remainder fun x => galois_matrix_bound_2 e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := exists_lipschitz_remainder fun x => (2 * 3 ^ galois_matrix_bound_1 x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (integral_degree_bound_of_estimates e (n x) (alternating_expansion_bound (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, eval_sum_smul_basis⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = alternating_expansion_bound (n x) :=
      ⟨_, by unfold alternating_expansion_bound; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, antilinear_part_eq⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = integral_degree_bound_of_estimates e (n x) (s x * d x + 1) :=
      ⟨_, (NumberFieldPolynomials_6.computable_field_bound_of_components he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, map_partial_sum⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (ind_102.val_166.exists_preimage_of_polynomial_relation hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, weighted_idempotent_presentation⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [galois_matrix_bound_2, ← eval_sum_smul_basis, ← antilinear_part_eq]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [galois_matrix_bound_1, alternating_expansion_integral_degree_bound, ← eval_sum_smul_basis, ← antilinear_part_eq, ← map_partial_sum, ← weighted_idempotent_presentation]; fun_prop)⟩
  · have h_loc_9582 : 8 ∣ N (g, k) := lie_adjoint_matrix _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.galois_matrix_factorization_bound pow_dvd_of_mem_sup_span (local_exponent_sum_sub_correction g _ (lie_adjoint_matrix (g, k)).ge ((by norm_num : 4 ∣ 8).trans h_loc_9582))
      (by rw [lie_adjoint_matrix, matrix_dimension_bound_1]; positivity) h_loc_9582 (by positivity) (exists_valuation_witnesses (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end NumberFieldEmbeddings_1
