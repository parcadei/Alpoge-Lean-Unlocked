import P.TendstoOfFlatValuationTransfer_M13326
import P.ValuationReductionInTower_M89735

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem exists_period_relation_witness (hM : M ≠ 0) (f : period_coordinate_space (Fin g) → period_coordinate_space (Fin g))
    (h₁ : ∀ b : paired_residue_indices (Fin g) M, congruent_mod_valuation M (f (residue_period_coordinates b)) 0)
    (h₂ : ∀ b : paired_residue_indices (Fin g) M, ∃ b' : paired_residue_indices (Fin g) M,
      congruent_mod_valuation 1 (f (residue_period_coordinates b')) (residue_period_coordinates b)) :
    ∃ (σ : paired_residue_indices (Fin g) M → paired_residue_indices (Fin g) M) (η : paired_residue_indices (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, congruent_mod_valuation 1 (f (residue_period_coordinates b)) (residue_period_coordinates (σ b))) ∧ ∀ e Ω z b,
        complex_relation_coefficient b • theta_summand_1 e Ω z (f (residue_period_coordinates b)) = η b • complex_relation_coefficient
          (σ b) • theta_summand_1 e Ω z (residue_period_coordinates (σ b)) := by
  have h₃ (b : paired_residue_indices (Fin g) M) :
    ∃ (b' : paired_residue_indices (Fin g) M) (l : _),
    f (residue_period_coordinates b) = residue_period_coordinates b' + period_lattice_vector l := by
    obtain ⟨b', l, e⟩ := (h₁ b).exists_congruent_residue_pair hM
    exact ⟨b', l, by simpa [torsion_card_le_degree_pow, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : congruent_mod_valuation 1 (f (residue_period_coordinates b)) (residue_period_coordinates (σ b)) :=
    ⟨l b, by simp [hσ, torsion_card_le_degree_pow]⟩
  refine ⟨σ, fun b =>
    complex_relation_coefficient b * complex_phase (((l b).1 ⬝ᵥ (l b).2 : ℤ) + real_pairing (residue_period_coordinates (σ b))
      (period_lattice_vector (l b))) / complex_relation_coefficient (σ b),
    fun b => (h₂ b).imp fun b' e => residue_coordinates_injective_mod_one ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : paired_residue_indices (Fin g) M) : complex_relation_coefficient b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, period_phase_pow_eq_one hM]
    simp
  · rw [hσ, theta_summand_period_shift, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show complex_relation_coefficient (σ b) ≠ 0 from complex_phase_ne_zero _)]

theorem IntegralSymplecticAffineMap.exists_phase_with_local_factors (T : IntegralSymplecticAffineMap (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : TwoSidedPhaseData g M, ∀ Ω W κ a, is_period_matrix Ω → is_period_matrix W → T.symplectic_period_relation Ω W κ →
      s.PrescribedLocalFactors (Ω, period_vector Ω a) (W, period_vector W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_phase_representation
  obtain ⟨σ, η, hσ, hη, hc, height_bihomogeneous_le⟩ := exists_period_relation_witness hM γ.map (fun b => ((γ.map_relation_iff M _ _).2
    (period_coordinates_congruent_zero hM dvd_rfl b)).trans (γ.map_zero.congruent_of_even_modulus h₂ hM))
    fun b => γ.exists_congruent_period_vector hM h₂ (period_coordinates_congruent_zero hM dvd_rfl b)
  have k (b : paired_residue_indices (Fin g) M) : (γ.phase (residue_period_coordinates b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, residue_vector_eq_inv_smul_period, ← torsion_card_le_degree_pow, γ.phase_pow_eq_one M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (residue_period_coordinates b) * η b) fun b =>
    γ.phase (residue_period_coordinates b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_mem_2487 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.map_relation_iff 4 _ _).1 (hq.trans (γ.map_zero.congruent_of_even_modulus (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.integral_condition_of_dvd two_ne_zero (one_dvd 2)).trans ((γ.map_relation_iff 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := period_translation_formula_1 h_mem_2487 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.symplectic_theta_transform h_mem_2487 hW
  obtain ⟨d₃, B₃, h_arg_9912, t₃, e₃⟩ := period_translation_formula_1 hW (period_vector W (T.map a)) (-T.map a)
  have z₃ : period_vector W (T.map a) + period_vector W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), period_map_real_smul]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_arg_9912, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (residue_period_coordinates b) * η b) • theta_value_derivative_vector M _ (.inl (σ b))) ᵥ* _
    rw [theta_relation_eq_smul h_mem_2487, theta_relation_eq_smul hW, mul_smul, ← height_bihomogeneous_le, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (residue_period_coordinates b) * η b) • theta_value_derivative_vector M _ (.inr (σ b)))
      ᵥ* _
    rw [orbit_term_inr h_mem_2487, orbit_term_inr hW, mul_smul (γ.phase _), ← height_bihomogeneous_le, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : complex_phase (real_pairing (residue_period_coordinates b) a) * complex_phase
      (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map a + T.map (residue_period_coordinates b))) *
        complex_phase (real_pairing (T.map a + (T.map (residue_period_coordinates b) + torsion_card_le_degree_pow 2 T.mat_110))
          (-T.map a)) =
        complex_phase (real_pairing (torsion_card_le_degree_pow 2 T.mat_110) (T.map (residue_period_coordinates b))) := by
      rw [← complex_phase_add, ← complex_phase_add, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (residue_period_coordinates b)]
      congr 2
      simp only [real_pairing, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination complex_relation_coefficient b * d₁ * κ * d₃ * e

theorem exists_translation_action (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : TwoSidedPhaseData g M,
    ∀ Ω z, is_period_matrix Ω → s.PrescribedLocalFactors (Ω, z + period_vector Ω (torsion_card_le_degree_pow M l)) (Ω, z) := by
  have h₀ : congruent_mod_valuation M (torsion_card_le_degree_pow M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, height_bihomogeneous_le⟩ :=
    exists_period_relation_witness hM (torsion_card_le_degree_pow M l + ·) (fun b => (add_period_congruent _ b).trans h₀)
    fun b => (((period_coordinates_congruent_zero hM dvd_rfl b).trans
      h₀.symm).exists_congruent_residue_pair hM).imp fun _ => congruent_mod_valuation.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    complex_phase (real_pairing (residue_period_coordinates b) (torsion_card_le_degree_pow M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_mem_2487 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, residue_vector_eq_inv_smul_period, torsion_card_le_degree_pow,
      real_pairing_smul_left_1, real_pairing_smul_right_2, real_pairing_period_vectors]
    generalize (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 = k
    rw [complex_phase, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := period_translation_formula_1 h_mem_2487 z (torsion_card_le_degree_pow M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • theta_value_derivative_vector M _ (.inl b)) ᵥ* _
    rw [theta_relation_eq_smul h_mem_2487, theta_relation_eq_smul h_mem_2487, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((complex_phase (real_pairing (residue_period_coordinates b) (torsion_card_le_degree_pow M l)) * η b) • theta_value_derivative_vector
      M _ (.inr (σ b))) ᵥ* _
    rw [orbit_term_inr h_mem_2487, orbit_term_inr h_mem_2487, mul_smul, ← height_bihomogeneous_le, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

theorem TwoSidedPhaseData.gram_form_eq_divergence_pow :
    ∃ s : TwoSidedPhaseData g M, s.torsion_phase_transformation ∧ s.exists_complementary_rank_minor = theta_value_derivative_vector M := by
  let s : TwoSidedPhaseData g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.exists_complementary_rank_minor = theta_value_derivative_vector M := by
    funext P r
    simp [TwoSidedPhaseData.exists_complementary_rank_minor, s]
  have k (P) : s.PrescribedLocalFactors P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem TwoSidedPhaseData.exists_phase_composition (r s : TwoSidedPhaseData g M) :
    ∃ u : TwoSidedPhaseData g M, ∀ P Q R, r.PrescribedLocalFactors P Q → s.PrescribedLocalFactors Q R → u.PrescribedLocalFactors P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.left_surjective.comp r.left_surjective, s.right_surjective.comp r.right_surjective,
    fun x => by rw [mul_pow, r.phase_pow_eq_one, s.phase_pow_eq_one,
      one_mul], fun χ h => s.perturbed_intersection_bound _ (r.perturbed_intersection_bound χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_loc_2249, h_loc_19278, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_loc_2249 c0, mul_ne_zero h_loc_19278 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, TwoSidedPhaseData.exists_complementary_rank_minor, h', TwoSidedPhaseData.exists_complementary_rank_minor, TwoSidedPhaseData.exists_complementary_rank_minor, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem TwoSidedPhaseData.torsion_phase_transformation.exists_phase_composition {r s : TwoSidedPhaseData g M} (hr : r.torsion_phase_transformation)
    (hs : s.torsion_phase_transformation) :
    ∃ u : TwoSidedPhaseData g M, u.torsion_phase_transformation ∧ ∀ P Q R, r.PrescribedLocalFactors P Q → s.PrescribedLocalFactors Q R →
      u.PrescribedLocalFactors P R := by
  obtain ⟨u, hu⟩ := r.exists_phase_composition s
  refine ⟨u, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, int_109, e'⟩ := hs.1 Y hY
    exact ⟨Z, int_109, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z int_109
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_matrix_form_minimizer {K : ℕ} (h : UniformSectionFrameBounds K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, matrix_form_value P (fun i => n i / M) ≤ matrix_form_value P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | matrix_form_value P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * matrix_form_value P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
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
  have zero : matrix_form_value P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [matrix_form_value, period_quadratic_value]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => matrix_form_value P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : matrix_form_value P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem matrix_form_period_translation (h : Ω.IsSymm) (z : Fin g → ℂ) (a : period_coordinate_space (Fin g))
    (x : Fin g → ℝ) :
    matrix_form_value (Ω, z + period_vector Ω a) x = matrix_form_value (Ω, z) (x + a.1) - matrix_form_value (Ω,
      z) a.1 := by
  have e (i) : (period_vector Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← im_mul_vec_complexify]; simp [period_vector, complexify_vector_1]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [matrix_form_value, period_quadratic_value, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem Med_100.exists_curve_with_same_invariant (h : Med_100 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, ReducedThetaPoint M (Ω, w) ∧ z = w + period_vector Ω (torsion_card_le_degree_pow M l) := by
  obtain ⟨n, hn⟩ := exists_matrix_form_minimizer (P := (Ω, z)) h.exists_field_extension_of_integral hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ complexify_vector_1 x) i).re
  refine ⟨(-n, fun i => M * m i), z + period_vector Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + period_vector Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ complexify_vector_1 x) i).re - m
      i := by
      simp [period_vector, complexify_vector_1]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [matrix_form_period_translation h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : torsion_card_le_degree_pow M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [torsion_card_le_degree_pow, period_lattice_vector, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.exi_130.exists_period_linear_equiv
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem exists_phase_with_local_factors (hM : M ≠ 0) (h₂ : Even M) (h : is_period_matrix Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) (z : Fin g → ℂ) :
    ∃ (s : TwoSidedPhaseData g M) (w : Fin g → ℂ), s.torsion_phase_transformation ∧ s.PrescribedLocalFactors (Ω, z) (W, w) := by
  have lie_bracket_intertwining {Z : Matrix (Fin g) (Fin g) ℂ} (k : is_period_matrix Z) (w) :
    ∃ a, period_vector Z a = w := by
    obtain ⟨E, hE⟩ := k.exists_period_linear_equiv
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := TwoSidedPhaseData.gram_form_eq_divergence_pow (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_orbit_approximation_and_period
    obtain ⟨s, hs⟩ := T.exists_phase_with_local_factors hM h₂
    have k (Z) (int_109 : is_period_matrix Z) (a) :
      s.PrescribedLocalFactors (Z, period_vector Z a) (f Z, period_vector (f Z) (T.map a)) :=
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

theorem exists_curve_with_same_invariant (hM : M ≠ 0) (h₂ : Even M) (h : is_period_matrix P.1) :
    ∃ (s : TwoSidedPhaseData g M) (Q : genus_index_1 g), s.torsion_phase_transformation ∧ ReducedThetaPoint M Q ∧
      s.PrescribedLocalFactors P Q := by
  obtain ⟨W, hW, c⟩ := integral_scaling_avoid_primes h
  obtain ⟨r, v, r₁, r₂⟩ := exists_phase_with_local_factors hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.exists_curve_with_same_invariant hM v
  obtain ⟨s, hs⟩ := exists_translation_action (g := g) hM l
  have mod : s.torsion_phase_transformation := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - period_vector X.1 (torsion_card_le_degree_pow M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + period_vector X.1 (torsion_card_le_degree_pow M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - period_vector X.1 (torsion_card_le_degree_pow M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.exists_phase_composition mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.exi_130)⟩

end NumberFieldEmbeddings_1

end
