import P.ExistsTranslationAction_M64043
import P.ExistsPlanarDistanceRepresentation_M90715
import P.ExistsPolynomialRelationOnCone_M71038

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

theorem TwoSidedPhaseData.gram_form_eq_divergence_pow : ∃ s : TwoSidedPhaseData g M, s.torsion_phase_transformation ∧ s.exists_complementary_rank_minor = theta_value_derivative_vector M := by
  let s : TwoSidedPhaseData g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.exists_complementary_rank_minor = theta_value_derivative_vector M := by
    funext P r
    simp [TwoSidedPhaseData.exists_complementary_rank_minor, s]
  have k (P) : s.PrescribedLocalFactors P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem TwoSidedPhaseData.exists_phase_composition (r s : TwoSidedPhaseData g M) :
    ∃ u : TwoSidedPhaseData g M, ∀ P Q R, r.PrescribedLocalFactors P Q → s.PrescribedLocalFactors Q R → u.PrescribedLocalFactors P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.left_surjective.comp r.left_surjective, s.right_surjective.comp r.right_surjective,
    fun x => by rw [mul_pow, r.phase_pow_eq_one, s.phase_pow_eq_one, one_mul], fun χ h => s.perturbed_intersection_bound _ (r.perturbed_intersection_bound χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_loc_2249, h_loc_19278, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_loc_2249 c0, mul_ne_zero h_loc_19278 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, TwoSidedPhaseData.exists_complementary_rank_minor, h', TwoSidedPhaseData.exists_complementary_rank_minor, TwoSidedPhaseData.exists_complementary_rank_minor, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem TwoSidedPhaseData.torsion_phase_transformation.exists_phase_composition {r s : TwoSidedPhaseData g M} (hr : r.torsion_phase_transformation) (hs : s.torsion_phase_transformation) :
    ∃ u : TwoSidedPhaseData g M, u.torsion_phase_transformation ∧ ∀ P Q R, r.PrescribedLocalFactors P Q → s.PrescribedLocalFactors Q R → u.PrescribedLocalFactors P R := by
  obtain ⟨u, hu⟩ := r.exists_phase_composition s
  refine ⟨u, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, int_109, e'⟩ := hs.1 Y hY
    exact ⟨Z, int_109, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z int_109
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_matrix_form_minimizer {K : ℕ} (h : UniformSectionFrameBounds K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, matrix_form_value P (fun i => n i / M) ≤ matrix_form_value P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | matrix_form_value P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * matrix_form_value P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [matrix_form_value, mul_add] at h2
    have abv_100 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at abv_100
      exact abv_100.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : matrix_form_value P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [matrix_form_value, period_quadratic_value]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => matrix_form_value P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : matrix_form_value P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem matrix_form_translate_eq_sub (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    matrix_form_value (Ω, z + eve_101 Ω a) x = matrix_form_value (Ω, z) (x + a.1) - matrix_form_value (Ω, z) a.1 := by
  have e (i) : (eve_101 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← im_mul_vec_real_1]; simp [eve_101, complex_of_rooted_direction_system]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [matrix_form_value, period_quadratic_value, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem Med_100.exists_curve_with_same_invariant (h : Med_100 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, ReducedThetaPoint M (Ω, w) ∧ z = w + eve_101 Ω (torsion_card_le_degree_pow M l) := by
  obtain ⟨n, hn⟩ := exists_matrix_form_minimizer (P := (Ω, z)) h.exists_field_extension_of_integral hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ complex_of_rooted_direction_system x) i).re
  refine ⟨(-n, fun i => M * m i), z + eve_101 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + eve_101 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ complex_of_rooted_direction_system x) i).re - m i := by
      simp [eve_101, complex_of_rooted_direction_system]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [matrix_form_translate_eq_sub h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : torsion_card_le_degree_pow M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.exi_130.exists_continuous_linear_equiv_uniformization
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem exists_phase_with_local_factors (hM : M ≠ 0) (h₂ : Even M) (h : Adj_101 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) (z : Fin g → ℂ) :
    ∃ (s : TwoSidedPhaseData g M) (w : Fin g → ℂ), s.torsion_phase_transformation ∧ s.PrescribedLocalFactors (Ω, z) (W, w) := by
  have lie_bracket_intertwining {Z : Matrix (Fin g) (Fin g) ℂ} (k : Adj_101 Z) (w) : ∃ a, eve_101 Z a = w := by
    obtain ⟨E, hE⟩ := k.exists_continuous_linear_equiv_uniformization
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := TwoSidedPhaseData.gram_form_eq_divergence_pow (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_orbit_approximation_and_period
    obtain ⟨s, hs⟩ := T.exists_phase_with_local_factors hM h₂
    have k (Z) (int_109 : Adj_101 Z) (a) : s.PrescribedLocalFactors (Z, eve_101 Z a) (f Z, eve_101 (f Z) (T.map a)) :=
      (hf Z int_109).2.2.elim fun κ => hs _ _ κ a int_109 (hf Z int_109).1
    have mod : s.torsion_phase_transformation := by
      constructor
      · rintro ⟨Z, v⟩ int_109
        obtain ⟨a, rfl⟩ := lie_bracket_intertwining (Z := Z) int_109 v
        exact ⟨_, (hf Z int_109).1, k Z int_109 a⟩
      · rintro ⟨Z, v⟩ int_109
        obtain ⟨a, rfl⟩ := lie_bracket_intertwining (Z := Z) int_109 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z int_109).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.exists_phase_composition mod
    obtain ⟨a, rfl⟩ := lie_bracket_intertwining (adjoint_approximation_of_generator_chain c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (adjoint_approximation_of_generator_chain c h) a)⟩

theorem exists_curve_with_same_invariant (hM : M ≠ 0) (h₂ : Even M) (h : Adj_101 P.1) :
    ∃ (s : TwoSidedPhaseData g M) (Q : genus_index_1 g), s.torsion_phase_transformation ∧ ReducedThetaPoint M Q ∧ s.PrescribedLocalFactors P Q := by
  obtain ⟨W, hW, c⟩ := integral_scaling_avoid_primes h
  obtain ⟨r, v, r₁, r₂⟩ := exists_phase_with_local_factors hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.exists_curve_with_same_invariant hM v
  obtain ⟨s, hs⟩ := exists_translation_action (g := g) hM l
  have mod : s.torsion_phase_transformation := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - eve_101 X.1 (torsion_card_le_degree_pow M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + eve_101 X.1 (torsion_card_le_degree_pow M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - eve_101 X.1 (torsion_card_le_degree_pow M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.exists_phase_composition mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.exi_130)⟩

end NumberFieldEmbeddings_1
