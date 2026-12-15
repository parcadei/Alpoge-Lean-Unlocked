import P.ProjectiveFieldBoundsForMatrixSubgroup_M10278
import P.FgAdjoinAndIsTranscendenceBasis_M19245
import P.MapZetaRatioInvAction_M57996

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry.Z
open Matrix Finset
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem exists_uniform_matrix_exponent_bound {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : Fintype.card ι ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧ ∀ (r : ℕ) (b b' : Fin r → Matrix ι ι ℤ) (x : ℝ), r ≤ Fintype.card (ι × ι) → 2 ≤ x →
    (∀ k i j, |(b k i j : ℝ)| ≤ x) → (∀ k i j, |(b' k i j : ℝ)| ≤ x) →
    (∀ y, exists_scaled_comparison_maps b (Fintype.linearCombination ℤ b' y) = 0 → y = 0) →
    ∃ (D : ℤ) (F : (Fin r → ℤ) →ₗ[ℤ] Fin r → ℤ), D ≠ 0 ∧ |(D : ℝ)| ≤ x ^ c ∧
      (∀ y, exists_scaled_comparison_maps b (Fintype.linearCombination ℤ b' (F y)) = D • y) ∧ ∀ p q i j,
      |((D • single p q 1 - Fintype.linearCombination ℤ b' (F (exists_scaled_comparison_maps b (single p q 1))) :
        Matrix ι ι ℤ) i j : ℝ)| ≤ x ^ c := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (ι × ι) = m := ⟨_, rfl⟩
  obtain ⟨k, prime_bound_of_valuation_reduction, hk⟩ : ∃ k : ℕ, k = m.factorial ∧ (m.factorial : ℝ) < 2 ^ k := ⟨_, rfl, PolynomialMatrix_4.lt_two_pow_of_le le_rfl⟩
  refine ⟨k + (k + (k + 2) * m + 1) + 1, PolynomialMatrix_4.valuation_comparison_of_relations hR (by rw [prime_bound_of_valuation_reduction, ← hm, Fintype.card_prod]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun r b b' x hr hx hb hb' h => ?_⟩
  clear prime_bound_of_valuation_reduction hκ hR
  rw [hm] at hr
  have x1 := one_le_two.trans hx
  have shifted_commutator_sandwich_eq_zero := hk.le.trans (pow_le_pow_left₀ zero_le_two hx k)
  have mul_106 := (Nat.cast_le.2 m.self_le_factorial).trans shifted_commutator_sandwich_eq_zero
  let G : Matrix (Fin r) (Fin r) ℤ := of fun i j => (b i * b' j).trace
  have e : ∀ y, exists_scaled_comparison_maps b (Fintype.linearCombination ℤ b' y) = G *ᵥ y := fun y => funext fun i => by
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul, mul_comm]; rfl
  have tb : ∀ k' (w : Matrix ι ι ℤ), (∀ i j, |(w i j : ℝ)| ≤ x) → |((b k' * w).trace : ℝ)| ≤ x ^ (k + 2) :=
    fun k' w hw => by
      have := abs_sum_smul_matrix_apply_le (fun p : ι × ι => hb k' p.1 p.2) fun p : ι × ι => hw p.2 p.1
      rw [Fintype.sum_prod_type, hm] at this
      exact this.trans (by rw [pow_add, sq]; gcongr)
  have pulled_back_operator_condition : ∀ A : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |(A i j : ℝ)| ≤ x ^ (k + 2)) →
      |(A.det : ℝ)| ≤ x ^ (k + (k + 2) * m) := fun A hA => by
    rw [Int.cast_det]
    refine (det_le (abv := AbsoluteValue.abs) hA).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul, pow_add _ k (_ * _), pow_mul]
    exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le hr)).trans shifted_commutator_sandwich_eq_zero)
      (pow_le_pow_right₀ (one_le_pow₀ x1) hr) (by positivity) (by positivity)
  have d1 := pulled_back_operator_condition G fun i j => tb i _ (hb' j)
  refine ⟨G.det, cramer G, fun h0 => (exists_mulVec_eq_zero_iff.2 h0).elim fun y hy =>
    hy.1 (h y ((e y).trans hy.2)), d1.trans (pow_le_pow_right₀ x1 (by omega)),
    fun y => (e _).trans (mulVec_cramer G y), fun p q i j => ?_⟩
  have s1 : ∀ i j, |((single p q 1 : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 := fun i j => by
    rw [single_apply]; split_ifs <;> simp
  have d2 := abs_sum_smul_matrix_apply_le (fun l => pulled_back_operator_condition (G.updateCol l (exists_scaled_comparison_maps b (single p q 1))) fun i j => by
    rw [updateCol_apply]
    split_ifs
    exacts [tb i _ fun i j => (s1 i j).trans x1, tb i _ (hb' j)]) fun l => hb' l i j
  rw [Matrix.sub_apply, Int.cast_sub, Fintype.linearCombination_apply, Matrix.sum_apply, pow_succ]
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [mul_two, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (s1 i j)).trans
    (d1.trans (pow_le_pow_right₀ x1 (by omega)))) (d2.trans ?_)
  rw [pow_add _ k (_ + 1), pow_succ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hr).trans mul_106) (by positivity)

theorem matrix_field_condition_holds_1 : rational_matrix_subspace_polynomial_bounds := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, evr_100, H⟩ := exists_uniform_matrix_exponent_bound hR hκ
  refine ⟨c, evr_100, fun U X hX h => ?_⟩
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {x | x ∈ (U : Set (Matrix ι ι ℚ)) ∧ ∃ z : Matrix ι ι ℤ, x = pairing_condition_of_abs_det_le z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
  choose m b e hb using f1
  rw [projective_point_field_condition, ← f2] at h
  have hr := map_ring_bifiltration_exp_mul_exp.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self, mul_one, ← Fintype.card_prod] at hr
  replace hb := fun k i j => (hb k i j).trans (le_add_of_nonneg_right zero_le_two)
  have shifted_commutator_sandwich_eq_zero : ∀ w, pairing_condition_of_abs_det_le w ∈ coordinate_eq_zero_of_single_mem_span (U : Set (Matrix ι ι ℚ)) ↔ exists_scaled_comparison_maps b w = 0 := fun w =>
    have : ∀ i, (pairing_condition_of_abs_det_le w * f i).trace = 0 ↔ exists_scaled_comparison_maps b w i = 0 := fun i => by
      rw [e, trace_mul_cast, Int.cast_eq_zero, trace_mul_comm]; rfl
    ⟨fun h => funext fun i => (this i).1 (h _ (m i)), fun h' y hy => trace_mul_eq_zero_of_mem_span
      (Set.forall_mem_range.2 fun i => (this i).2 (congrFun h' i)) (h hy)⟩
  have mul_106 : ∀ y, pairing_condition_of_abs_det_le (Fintype.linearCombination ℤ b y) = ∑ i, (y i : ℚ) • f i := fun y => by
    change homogeneous_frobenius_lift _ = _
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, e, Int.cast_smul_eq_zsmul]
    rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ y, pairing_condition_of_abs_det_le (Fintype.linearCombination ℤ b y) ∈ U := fun y =>
    mul_106 y ▸ U.sum_mem fun i _ => U.smul_mem _ (m i)
  have scaled_product_le_scaled_sq : ∀ y, pairing_condition_of_abs_det_le (Fintype.linearCombination ℤ b y) = 0 → y = 0 := fun y h => funext fun i =>
    Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 map_ring_bifiltration_exp_mul_exp _ ((mul_106 y).symm.trans h) i)
  refine ⟨fun x hx => ?_, fun nd => ?_⟩
  · obtain ⟨D, F, padic_field_derivation, -, h1, h2⟩ := H _ b (fun k => (b k)ᵀ) _ hr (le_add_of_nonneg_left hX) hb
      (fun k i j => hb k j i) fun y h => scaled_product_le_scaled_sq y (trace_conjTranspose_mul_self_eq_zero_iff.1 (by
        have := (shifted_commutator_sandwich_eq_zero _).2 h _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y)
        rwa [show Fintype.linearCombination ℤ (fun k => (b k)ᵀ) y = (Fintype.linearCombination ℤ b y)ᵀ by
          simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul]] at this))
    obtain ⟨s, z, s0, e⟩ := eval_weighted_homogeneous_scale x
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℤ, ∀ w, Φ w =
        D • w - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) (F (exists_scaled_comparison_maps b w)) :=
      ⟨D • LinearMap.id - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) ∘ₗ F ∘ₗ exists_scaled_comparison_maps b, fun _ => rfl⟩
    have : homogeneous_frobenius_lift (Φ z) = (D : ℚ) • (s : ℚ) • x := by
      rw [hΦ, (shifted_commutator_sandwich_eq_zero z).1 fun y hy => by rw [e, smul_mul_assoc, trace_smul, hx y hy, smul_zero], map_zero,
        map_zero, sub_zero, map_smul, ← e, Int.cast_smul_eq_zsmul]
      rfl
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ s0, ← Submodule.smul_mem_iff _
      (show (D : ℚ) ≠ 0 from Int.cast_ne_zero.2 padic_field_derivation), ← this, ← sum_eq_single_of_eq_neutral z, map_sum, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, map_smul]
    refine zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨(shifted_commutator_sandwich_eq_zero (Φ _)).2 (by rw [hΦ, map_sub, h1, map_smul, sub_self]), Φ _, rfl, by
      rw [hΦ]; exact h2 q.1 q.2⟩
  · obtain ⟨D, F, padic_field_derivation, h0, h1, -⟩ := H _ b b _ hr (le_add_of_nonneg_left hX) hb hb fun y h =>
      scaled_product_le_scaled_sq y (nd _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y) ((shifted_commutator_sandwich_eq_zero _).2 h))
    refine ⟨D.natAbs, ⟨Int.natAbs_pos.2 padic_field_derivation, fun A => ⟨_, ad_mul_vec_eq_inclusion_mul_ad_mul_projection (F (exists_scaled_comparison_maps b (D.sign • A))), ?_⟩⟩, by
      rwa [Nat.cast_natAbs, Int.cast_abs]⟩
    have := (shifted_commutator_sandwich_eq_zero (D • D.sign • A - Fintype.linearCombination ℤ b (F (exists_scaled_comparison_maps b (D.sign • A))))).2 (by
      rw [map_sub, h1, map_smul _ D, sub_self])
    change homogeneous_frobenius_lift _ ∈ _ at this
    rwa [map_sub, smul_smul, Int.mul_sign_self, map_smul, ← Int.cast_smul_eq_zsmul ℚ,
      Int.cast_natCast] at this

theorem matrix_condition_of_maximal_difference (r : maximal_valuation_difference) : projective_field_bounds_for_matrix_subgroups := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, evr_100, H⟩ := matrix_field_condition_holds_1 ι R₀ hR hκ
  obtain ⟨k, prime_bound_of_valuation_reduction, hk⟩ : ∃ k : ℕ, k = Fintype.card ι * 2 ∧ (Fintype.card ι * 2 : ℝ) < 2 ^ k :=
    ⟨_, rfl, PolynomialMatrix_4.lt_two_pow_of_le (by push_cast; rfl)⟩
  have local_congruence_of_intertwining : ∀ (U : Set (Matrix ι ι ℚ)) X Y, X ≤ Y → projective_point_field_condition U X → projective_point_field_condition U Y := fun U X Y h s x hx =>
    Submodule.span_mono (by
      rintro _ ⟨h1, z, h2, h3⟩; exact ⟨h1, z, h2, fun i j => (h3 i j).trans h⟩) (s hx)
  refine ⟨(k + (c + 1) + 2) * c, PolynomialMatrix_4.con_101 (k := 1) hR (by rw [prime_bound_of_valuation_reduction]; have := PolynomialMatrix_4.exists_alg_hom_of_relations 1 hκ; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun X hX => ?_⟩
  clear prime_bound_of_valuation_reduction evr_100 hκ hR
  have deformed_anticommutator : 2 ≤ X + 2 := le_add_of_nonneg_left hX
  have x1 := one_le_two.trans deformed_anticommutator
  have ker : ∀ (S : Set (Matrix ι ι ℤ)) (W : Set (Matrix ι ι ℚ)),
      (∀ z ∈ S, ∀ i j, |(z i j : ℝ)| ≤ (X + 2) ^ (k + (c + 1))) →
      (∀ x, x ∈ W ↔ ∀ z ∈ S, (x * pairing_condition_of_abs_det_le z).trace = 0) → projective_point_field_condition W ((X + 2) ^ ((k + (c + 1) + 2) * c)) :=
    fun S W h1 h2 => by
      convert local_congruence_of_intertwining _ _ _ (up deformed_anticommutator (by positivity) le_rfl c) (H (Submodule.span ℚ (pairing_condition_of_abs_det_le '' S)) _ (by positivity)
        (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
          ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, h1 z hz⟩))).1 using 1
      exact Set.ext fun x => (h2 x).trans ⟨fun h y hy => trace_mul_eq_zero_of_mem_span (Set.forall_mem_image.2 h) hy,
        fun h z hz => h _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
  have two : ∀ {s t : ℤ}, |(s : ℝ)| ≤ Fintype.card ι * ((X + 2) * (X + 2) ^ c) →
      |(t : ℝ)| ≤ Fintype.card ι * ((X + 2) ^ c * (X + 2)) → |((s - t : ℤ) : ℝ)| ≤ (X + 2) ^ (k + (c + 1)) :=
    fun h1 h2 => by
      rw [Int.cast_sub, pow_add, pow_succ]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two deformed_anticommutator k)) (by positivity))))
  let gen := fun (U : Set (Matrix ι ι ℚ)) (Y : ℝ) =>
    {z : Matrix ι ι ℤ | pairing_condition_of_abs_det_le z ∈ U ∧ ∀ i j, |(z i j : ℝ)| ≤ Y}
  have mem : ∀ U : Submodule ℚ (Matrix ι ι ℚ), projective_point_field_condition (U : Set (Matrix ι ι ℚ)) X → ∀ x, x ∈ U ↔
      ∀ z ∈ gen (coordinate_eq_zero_of_single_mem_span U) ((X + 2) ^ c), (x * pairing_condition_of_abs_det_le z).trace = 0 := fun U s x =>
    ⟨fun h z hz => (trace_mul_comm _ _).trans (hz.1 x h), fun h => (r ι U).1.subset fun y hy => trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) ((H U X hX s).1 hy)⟩
  have finite_type_countable_fibre_relations : ∀ a b c d : Matrix ι ι ℤ, pairing_condition_of_abs_det_le (a * b - c * d) = pairing_condition_of_abs_det_le a * pairing_condition_of_abs_det_le b - pairing_condition_of_abs_det_le c * pairing_condition_of_abs_det_le d := fun a b c d => by
    ext; simp [pairing_condition_of_abs_det_le, mul_apply]
  refine ⟨(local_congruence_of_intertwining · X), fun E hE => ker (Set.range fun p : ι × ι => single p.2 p.1 1 * E -
    single p.1 p.2 (-1) * Eᵀ) _ (Set.forall_mem_range.2 fun p i j => ?_) fun x => ?_, fun U U' s s' =>
    ⟨SetLike.coe_subset_coe.2 (sup_le (fun x hx => Submodule.span_mono (fun _ h => ?_) (s hx))
      fun x hx => Submodule.span_mono (fun _ h => ?_) (s' hx)),
    ker (gen (coordinate_eq_zero_of_single_mem_span U) ((X + 2) ^ c) ∪ gen (coordinate_eq_zero_of_single_mem_span U') ((X + 2) ^ c)) _ (fun z hz i j =>
      (hz.elim (·.2 i j) (·.2 i j)).trans (pow_le_pow_right₀ x1 (by omega))) fun x =>
      (and_congr (mem U s x) (mem U' s' x)).trans forall₂_or_left.symm,
    ker (Set.image2 (fun y z => y * z - z * y) (gen U X) (gen (coordinate_eq_zero_of_single_mem_span U') ((X + 2) ^ c))) _
      (Set.forall_mem_image2.2 fun y hy z hz i j => ?_) fun x => ?_⟩⟩
  · have s1 : ∀ (p q : ι) (t : ℤ), |(t : ℝ)| ≤ 1 → ∀ i j, |((single p q t : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 :=
      fun p q t h i j => by rw [single_apply]; split_ifs <;> simp [h]
    have s2 : ∀ i j, |(E i j : ℝ)| ≤ 1 := fun i j => by exact_mod_cast hE.2 i j
    exact two (abs_sum_smul_matrix_apply_le (fun l => (s1 _ _ _ (by simp) i l).trans x1) fun l => (s2 l j).trans (one_le_pow₀ x1))
      (abs_sum_smul_matrix_apply_le (fun l => (s1 _ _ _ (by simp) i l).trans (one_le_pow₀ x1)) fun l => (s2 j l).trans x1)
  · rw [Set.forall_mem_range, Prod.forall]
    refine Matrix.ext_iff.symm.trans (forall₂_congr fun i j => Eq.congr ?_ rfl)
    have bounded_complexity_polynomial_locus : ∀ (i j : ι) (t : ℤ), pairing_condition_of_abs_det_le (single i j t) = single i j (t : ℚ) := fun i j t =>
      Matrix.map_single i j t (Int.castRingHom ℚ)
    rw [finite_type_countable_fibre_relations, bounded_complexity_polynomial_locus, bounded_complexity_polynomial_locus, trace_mul_comm, sub_mul, trace_sub, mul_assoc, mul_assoc, trace_single_mul,
      trace_single_mul, show pairing_condition_of_abs_det_le Eᵀ * x = (xᵀ * pairing_condition_of_abs_det_le E)ᵀ from (transpose_mul xᵀ _).symm, transpose_apply]
    simp [add_comm]
  · exact ⟨Submodule.mem_sup_left h.1, h.2⟩
  · exact ⟨Submodule.mem_sup_right h.1, h.2⟩
  · have := fun i j => (hy.2 i j).trans (le_add_of_nonneg_right zero_le_two)
    exact two (abs_sum_smul_matrix_apply_le (this i) fun l => hz.2 l j) (abs_sum_smul_matrix_apply_le (hz.2 i) fun l => this l j)
  · have : ∀ y z : Matrix ι ι ℤ, (x * pairing_condition_of_abs_det_le (y * z - z * y)).trace = ((x * pairing_condition_of_abs_det_le y - pairing_condition_of_abs_det_le y * x) * pairing_condition_of_abs_det_le z).trace :=
      fun y z => by
        rw [finite_type_countable_fibre_relations, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc (pairing_condition_of_abs_det_le y), trace_mul_comm (pairing_condition_of_abs_det_le y), mul_assoc,
          mul_assoc]
    simp only [Set.forall_mem_image2, this, ← mem U' s']
    exact ⟨fun h y hy => h _ hy.1, fun h y hy => (Submodule.span_le (p := U'.comap (LinearMap.mulLeft ℚ x -
      LinearMap.mulRight ℚ x))).2 (by rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) (s hy)⟩

end MatrixSubmoduleGeometry.Z
