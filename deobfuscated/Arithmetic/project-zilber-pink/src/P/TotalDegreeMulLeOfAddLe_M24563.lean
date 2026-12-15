import P.GermValueMul_M27053
import P.CoefficientBoundOfAlgebraicIndependenc_M33995
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def multivariate_polynomial_condition_99 : Prop := ∀ g, ThresholdIndexedPath fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ exi_130 g, ∃ τ' ∈ exi_130 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : power_series_order_ideal g → ℤ, σ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (y i : ℚ) / L) =
      κ * exists_rational_intertwiner_of_weight_vanishing τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem map_ex_of_dvd {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := map_ex_int_mul h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem total_degree_mul_le_of_add_le (a b : ℤ) : coefficient_bound_of_algebraic_independence g a * coefficient_bound_of_algebraic_independence g b = coefficient_bound_of_algebraic_independence g (a * b) := by simp [coefficient_bound_of_algebraic_independence, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem coefficient_bound_relation {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : ConjugatePeriodLattice N (coefficient_bound_of_algebraic_independence g a) (coefficient_bound_of_algebraic_independence g b) := by
  have : lie_representation_of_adjoint_generation N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = lie_representation_of_adjoint_generation N (b • 1) := by rw [lie_representation_zsmul, lie_representation_zsmul, h]
  rw [conjugate_period_lattice_iff_local]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem symplectic_similitude_identity (k : ℤ) : (coefficient_bound_of_algebraic_independence g k)ᵀ * J (Fin g) ℤ * coefficient_bound_of_algebraic_independence g k = k • J (Fin g) ℤ := by
  simp [coefficient_bound_of_algebraic_independence, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem independence_coefficient_product_bound {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : ConjugatePeriodLattice N (coefficient_bound_of_algebraic_independence g k * coefficient_bound_of_algebraic_independence g k') 1 := by
  rw [total_degree_mul_le_of_add_le, ← singleton_weight_matrix_equals_diagonal]
  have := map_ex_int_mul h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact coefficient_bound_relation (zmod_eq_of_exponential_eq hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem complex_transform_neg (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) : period_point_functional τ (-y) = period_point_functional τ y := by
  rw [period_point_functional, period_point_functional, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem theta_value_eq_scaled_eval (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : number_field_evaluation_estimate M τ c = period_point_functional τ ((M : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun i => (c i : ℕ)) := by
  rw [← transform_div_nat, number_field_evaluation_estimate]; simp
theorem rescaled_vector_mem {M : ℕ} (hM : 0 < M) (m : power_series_order_ideal g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m ∈ adjoint_orbit_functions (power_series_order_ideal g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact integer_frequency_mem m

theorem geometric_reduction_of_algebraic_tower (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (hB : absolute_value_hypothesis) (hC : multivariate_polynomial_condition_99) : unlikely_intersection_height_bound_2 := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_le_2234 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have h_le_2737 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_le_2234 h) 2)
  have coefficient_norm_4 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => automorphism_preserves_roots σ (hL2 n)
  have : ∀ n, ∃ t ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) →
      σ (period_point_functional τ y) = s * period_point_functional t (com_124 (coefficient_bound_of_algebraic_independence g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [transform_div_nat, transform_div_nat, ← complexify_matrix_mul_vec_eq, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs wed_100 using this
  have : ∀ n, ∃ δ : upper_half_plane_relation g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ ConjugatePeriodLattice (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, period_point_functional (t (n + 1)) y = κ * period_point_functional (t n) (com_124 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := automorphism_preserves_roots σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ (com_124 (coefficient_bound_of_algebraic_independence g k') *ᵥ z)) = s m * period_point_functional (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (independence_coefficient_product_bound (hL2 n) (map_ex_of_dvd (hL2 m) (h_le_2737 hm) (hk m)) hk').complex_matrix_vector_shift dvd_rfl hz
        rw [wed_100 m _ (smul_mul_vec_mem_of_integral _ (smul_mem_of_dvd (h_le_2234 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (approximate_translations_of_small_range l1 (ht m)).eve_101 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, theta_value_eq_scaled_eval, theta_value_eq_scaled_eval, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (rescaled_vector_mem (hL n) _), a (n + 1) n.le_succ _ (rescaled_vector_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := quadratic_matrix_transformation l1 exists_square_decomposition_of_quartic γ (ht (n + 1)) (eliminant_invariant_of_congruent l1 (B.symplectic_phase_eq γ hγ))
    rw [← e] at h
    have commuting_matrix_polynomial_relation := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.symplectic_phase_eq γ hγ with c | c
    · exact ⟨γ.1, commuting_matrix_polynomial_relation, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using commuting_matrix_polynomial_relation, conjugate_period_lattice_iff_local.2 (by rw [map_neg, conjugate_period_lattice_iff_local.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, complex_transform_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → upper_half_plane_relation g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have scaled_corrections_mem_valuation_subring : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, period_point_functional (t n) y = c * period_point_functional (t 0) (com_124 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → upper_half_plane_relation g ℤ := fun n => P n * coefficient_bound_of_algebraic_independence g (k n)
  have v1 : ∀ a b, a ≤ b → ConjugatePeriodLattice (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : lie_representation_of_adjoint_generation (2 * Lv a) (P a) = lie_representation_of_adjoint_generation (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, conjugate_period_lattice_iff_local.1 ((d2 b).integral_condition_of_dvd (Nat.mul_dvd_mul_left 2 (h_le_2234 h))), map_one, mul_one]
    have h2 := (coefficient_bound_relation (g := g) (zmod_eq_of_exponential_eq (hL2 a) ((hk a).symm.trans (map_ex_of_dvd (hL2 b) (h_le_2737 h) (hk b))))).integral_condition_of_dvd (coefficient_norm_4 a)
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, h1, conjugate_period_lattice_iff_local.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ y) = s 0 * period_point_functional (t 0) (com_124 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := scaled_corrections_mem_valuation_subring n
    have a : ∀ y, (Lv n : ℂ) • y ∈ adjoint_orbit_functions (power_series_order_ideal g) → σ (period_point_functional τ y) = s n * c * period_point_functional (t 0) (com_124 (v n) *ᵥ y) := fun y hy => by
      rw [wed_100 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.exists_bounded_eliminant_of_invariant_family τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [theta_value_eq_scaled_eval, ← map_ne_zero σ] at h0
    have hy := rescaled_vector_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).complex_matrix_vector_shift (N := M) (by simp [Lv]) hy
    have a1 := wed_100 0 _ (smul_mem_of_dvd (hML 0) hy)
    have a2 := a _ (smul_mem_of_dvd (hML n) hy)
    rw [← one_mul (coefficient_bound_of_algebraic_independence g (k 0)), ← P0, e, (approximate_translations_of_small_range l1 (ht 0)).eve_101 (smul_mul_vec_mem_of_integral _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let reindex_sigma_of_admissible : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have ist_101 : ∀ N, 0 < N → N ∣ 2 * Lv (reindex_sigma_of_admissible N) := fun N hN => by
    simp only [reindex_sigma_of_admissible]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (reindex_sigma_of_admissible N), galois_level_compatibility_iff.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (reindex_sigma_of_admissible N),
    map_ex_of_dvd (hL2 _) ((ist_101 N hN).trans (coefficient_norm_4 _)) (hk _), conjugate_period_lattice_iff_local.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_of_dvd ?_ hy)⟩, k 0, by simp [reindex_sigma_of_admissible, v, P0, coefficient_bound_of_algebraic_independence], ?_⟩
  · rcases le_total (reindex_sigma_of_admissible N) (reindex_sigma_of_admissible N') with h | h
    · exact (v1 _ _ h).integral_condition_of_dvd (ist_101 N (Nat.pos_of_dvd_of_pos b a))
    · exact conjugate_period_lattice_iff_local.2 (conjugate_period_lattice_iff_local.1 ((v1 _ _ h).integral_condition_of_dvd (b.trans (ist_101 N' a)))).symm
  · calc _ = (coefficient_bound_of_algebraic_independence g (k (reindex_sigma_of_admissible N)))ᵀ * ((P (reindex_sigma_of_admissible N))ᵀ * J (Fin g) ℤ * P (reindex_sigma_of_admissible N)) * coefficient_bound_of_algebraic_independence g (k (reindex_sigma_of_admissible N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(scaled_corrections_mem_valuation_subring _).1, symplectic_similitude_identity]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (ist_101 N' a)))
  · have := map_ex_of_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (coefficient_norm_4 0)) (hk 0)
    exact_mod_cast this

theorem exists_congruent_galois_level_lift (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h1 : unlikely_intersection_height_bound_2) (τ τ' : WittCoordinateLift g) (u : ℕ → upper_half_plane_relation g ℤ) (h : GaloisLevelCompatibility σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : WittCoordinateLift g) (hτ₁ : τ₁ ∈ exi_130 g) : ∃ τ₁' u₁, GaloisLevelCompatibility σ τ₁ τ₁' u₁ ∧ congruent_at_prime N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, evr_100, blm_100, def_100⟩ := addition_formula_derivatives (approximate_translations_of_small_range l1 h.src) (approximate_translations_of_small_range l1 h.src) (approximate_translations_of_small_range l1 m.tgt) (approximate_translations_of_small_range l1 h.tgt)
    (galois_level_compatibility_iff.1 m).2.2 (galois_level_compatibility_iff.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace evr_100 : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using evr_100
  obtain ⟨w, monodromy_sup, hw⟩ := (galois_level_compatibility_iff.1 m).2.2.exi_104 (approximate_translations_of_small_range l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (monodromy_sup.trans (galois_level_compatibility_iff.1 h).2.2).val
  have hχ := character_mul_vec_eq (approximate_translations_of_small_range l1 m.tgt) (approximate_translations_of_small_range l1 h.tgt) evr_100 (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : ConjugatePeriodLattice (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := conjugate_period_lattice_iff_local.2 (by
      rw [map_mul, ← mul_one (u _), conjugate_period_lattice_iff_local.1 (blm_100 _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, specialize_integer_variables⟩ := this.complex_matrix_vector_shift dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [specialize_integer_variables, (approximate_translations_of_small_range l1 h.tgt).eve_101 (smul_mul_vec_mem_of_integral _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic g).1 _ _ _ _ _ _ _ m₁ (galois_level_compatibility_refl l1 exists_square_decomposition_of_quartic ⟨B, SymplecticGroup.mem_iff'.2 evr_100⟩ m₁.tgt hχ),
    conjugate_period_lattice_iff_local.2 ?_⟩
  have a := (coefficient_bound_relation (g := g) (zmod_eq_of_exponential_eq hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).integral_condition_of_dvd hd
  rw [← mul_one (u N), conjugate_period_lattice_iff_local.1 (blm_100 N hN), map_mul, map_mul, conjugate_period_lattice_iff_local.1 (m.cyclotomic_exponents_compatible N _ hM2 hd), conjugate_period_lattice_iff_local.1 (m₁.cyclotomic_exponents_compatible N _ hM2 hd),
    e, e₁]
  exact congrArg _ (conjugate_period_lattice_iff_local.1 a)

theorem rational_shift_phase (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℚ) (m : power_series_order_ideal g → ℤ) : exists_rational_intertwiner_of_weight_vanishing τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * exists_rational_intertwiner_of_weight_vanishing τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := by ext i; simp [int_family_apply]
  rw [theta_translate_eq_exp_mul, theta_translate_eq_exp_mul, this, complex_function_transform_add_shift, exists_bounded_eliminant_of_invariant_family, ← determinant_product_equations_add, symplectic_pairing_eq_dot_difference]
  congr 2
  simp only [dotProduct, int_family_apply, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem trace_span_comparison (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (level_function_space M : Set (WittCoordinateLift g → ℂ)) ⊆ level_function_space M' ∧ trace_span_of_paired_scalars g M' ≤ trace_span_of_paired_scalars g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : FiniteRelationWitnesses g M → FiniteRelationWitnesses g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, number_field_evaluation_estimate (M * e) τ ∘ φ = number_field_evaluation_estimate M τ := fun τ => by
    ext c; simp only [number_field_evaluation_estimate, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end SiegelGeometry.number_field_prime_condition_16
