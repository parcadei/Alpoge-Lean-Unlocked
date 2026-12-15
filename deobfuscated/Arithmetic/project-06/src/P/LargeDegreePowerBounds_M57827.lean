module
public import P.NumberFieldPrimeHypothesis_M34186
public import P.FiniteValuationNeOne_M65571
public import P.RealCastFinrankRatPos_M73797
public import P.HeightAlgebraMap_M65979

@[expose] public section

open Corollaries_1 AbcStatement_1 Real NumberField IsDedekindDomain Module Polynomial
open scoped Classical

namespace PrimeValuations.J

theorem app_100 {B A Q r h ϖ l ε L S D : ℝ} (hB : 10 ^ 80 ≤ B) (exists_preimage_of_mem_degree_zero : 0 ≤ A) (AB : A ≤ B) (L1 : 1 ≤ L) (differential_entries : L ^ 3 ≤ Q)
    (rational_coefficient_bound : S ≤ Q) (hr : B * (B * Q) ≤ r) (h0 : 0 ≤ h) (h_ne_zero_341 : 0 ≤ ϖ) (ε0 : 0 ≤ ε) (h_arg_5939 : B * ε ≤ 1 / 1000)
    (hϖ : B * Q * ϖ ≤ h / 1000) (DualDerivationBasis : D ≤ r ^ 2) (h1 : l ≤ ε * (h + L ^ 3 + ϖ) + 10 * L ^ 2 * (1 + ϖ))
    (h2 : h ≤ 12 / 11 * (L + 7 / 8 * h + ϖ) + A * (l + S) + 10 ^ 4)
    (h3 : r ^ 4 ≤ 10 ^ 50 * (D + r ^ 2 * √D) * (h + L ^ 3 + ϖ) + 100 * l) : False := by
  have L2 : L ^ 2 ≤ Q := (pow_le_pow_right₀ L1 (by norm_num)).trans differential_entries
  have period_coordinate_list : L ≤ Q := (le_self_pow₀ L1 (by norm_num)).trans differential_entries
  have vector_submodule_of_matrix : 1 ≤ B := by linarith
  have is_conjugate_at_level : Q ≤ B * Q := le_mul_of_one_le_left (by linarith) vector_submodule_of_matrix
  have minor_function_space : B ≤ B * Q := le_mul_of_one_le_right (by linarith) (by linarith)
  have a1 : ϖ ≤ B * Q * ϖ := le_mul_of_one_le_left h_ne_zero_341 (by linarith)
  have a2 := mul_le_mul_of_nonneg_right h_arg_5939 (by positivity : 0 ≤ h + L ^ 3 + ϖ)
  have a3 : B * (L ^ 2 * (1 + ϖ)) ≤ B * (Q * (1 + ϖ)) := by gcongr
  have u0 : 0 ≤ ε * (h + L ^ 3 + ϖ) + 10 * L ^ 2 * (1 + ϖ) := by positivity
  have le_one_sub_inv_mul := (mul_le_mul_of_nonneg_left h1 exists_preimage_of_mem_degree_zero).trans (mul_le_mul_of_nonneg_right AB u0)
  have iterate_two_pow_le_ack := h1.trans (le_mul_of_one_le_left u0 vector_submodule_of_matrix)
  have iterate_ack_le_higher_ack := (mul_le_mul_of_nonneg_left rational_coefficient_bound exists_preimage_of_mem_degree_zero).trans (mul_le_mul_of_nonneg_right AB (by linarith))
  have a7 : h ≤ 1000 * (B * Q) := by linarith
  have iterate_ack_six_le_ack_eight : l ≤ 100 * (B * Q) := by linarith
  have hierarchy_le_of_domain_vector : h + L ^ 3 + ϖ ≤ 3000 * (B * Q) := by linarith
  generalize B * Q = R at *
  have evr_100 := (mul_le_mul_of_nonneg_right hB (by linarith)).trans hr
  have r1 : 1 ≤ r := by linarith
  have blm_100 : D + r ^ 2 * √D ≤ r ^ 3 + r ^ 2 * r := add_le_add (DualDerivationBasis.trans (pow_le_pow_right₀ r1 (by norm_num)))
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨by linarith, DualDerivationBasis⟩) (by positivity))
  have def_100 := mul_le_mul blm_100 hierarchy_le_of_domain_vector (by positivity) (by positivity)
  have par_102 := mul_le_mul_of_nonneg_right evr_100 (by positivity : 0 ≤ r ^ 3)
  have auxiliary_height_bound : R ≤ R * r ^ 3 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ r1)
  linarith

theorem large_degree_power_bounds {B p : ℝ} {m : ℕ} (hB : 10 ^ 80 ≤ B) (m1 : 4 ≤ m) (mul_pair_indexed_matrix_apply : m ≤ 5 * B) (h : B ^ (10 ^ 10 * m) ≤ p) :
    1 ≤ log p ∧ B * (B * (1 + log p) ^ m) ≤ p ^ (1 / 160 : ℝ) ∧ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) ≤ p ^ (1 / 160 : ℝ) := by
  have constantZero_1 : 0 < B := by linarith
  have evr_100 : 1 ≤ log B := (le_log_iff_exp_le constantZero_1).2 (by linarith [exp_one_lt_three])
  have k := log_le_log (by positivity) h
  rw [log_pow, Nat.cast_mul] at k
  have number_field_polynomial_data_2 : (4 : ℝ) ≤ m := by exact_mod_cast m1
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right number_field_polynomial_data_2 (zero_le_one.trans evr_100)
  rw [rpow_def_of_pos (lt_of_lt_of_le (by positivity) h)]
  generalize log p = L at *
  norm_num at k
  have L1 : 4 * 10 ^ 10 ≤ L := by linarith
  have h_loc_19327 : 0 < 1 + L := by linarith
  refine ⟨by linarith, (log_le_iff_le_exp (by positivity)).1 ?_, exp_le_exp.2 ?_⟩
  · rw [log_mul constantZero_1.ne' (by positivity), log_mul constantZero_1.ne' (by positivity), log_pow]
    have a := log_le_sub_one_of_pos (x := (1 + L) / (1000 * m)) (by positivity)
    rw [log_div h_loc_19327.ne' (by positivity)] at a
    have b : log (1000 * m) ≤ log (B ^ 2) := log_le_log (by positivity) (by nlinarith)
    rw [log_pow] at b
    have c : m * log (1 + L) ≤ m * ((1 + L) / (1000 * m) + 2 * log B) := by
      gcongr; norm_num at b; linarith
    rw [mul_add, show m * ((1 + L) / (1000 * m)) = (1 + L) / 1000 by field_simp] at c
    linarith
  · obtain ⟨x, x0, x1, deformed_anticommutator⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 4 = 1 + L ∧ (1 + L) ^ (3 / 4 : ℝ) = x ^ 3 :=
      ⟨(1 + L) ^ (1 / 4 : ℝ), by positivity, by rw [← rpow_mul_natCast h_loc_19327.le]; norm_num,
        by rw [← rpow_mul_natCast h_loc_19327.le]; norm_num⟩
    have : 400 ≤ x := le_of_pow_le_pow_left₀ four_ne_zero x0 (by linarith)
    have := mul_le_mul_of_nonneg_right this (pow_nonneg x0 3)
    rw [deformed_anticommutator]; linarith

variable {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)

theorem exists_number_field_realizing_root {z : ℂ} {a : K} {n : ℕ} (n0 : n ≠ 0) (h : z ^ n = ι a) : ∃ (L : Type) (_ : Field L)
    (_ : NumberField L) (ι' : L →+* ℂ) (f : K →+* L) (b : L), ι' b = z ∧ (∀ x, ι' (f x) = ι x) ∧
    finrank ℚ L ≤ n * finrank ℚ K := by
  letI := ι.toAlgebra
  have e : aeval z (X ^ n - C a) = 0 := by simp [h, RingHom.algebraMap_toAlgebra]
  have i : IsIntegral K z := ⟨_, monic_X_pow_sub_C a n0, e⟩
  have := IntermediateField.adjoin.finiteDimensional i
  have := NumberField.of_module_finite K (IntermediateField.adjoin K {z})
  refine ⟨IntermediateField.adjoin K {z}, inferInstance, this, algebraMap _ ℂ, algebraMap K _,
    IntermediateField.AdjoinSimple.gen K z, rfl, fun _ => rfl, ?_⟩
  rw [← finrank_mul_finrank ℚ K (IntermediateField.adjoin K {z}), mul_comm, IntermediateField.adjoin.finrank i]
  exact Nat.mul_le_mul_right _ ((natDegree_le_natDegree (minpoly.min K z (monic_X_pow_sub_C a n0) e)).trans_eq
    natDegree_X_pow_sub_C)

theorem nor_100 (hE : Ext) (G : (ℂ ≃+* ℂ) → Prop) (mul : ∀ σ ρ, G σ → G ρ → G (σ.trans ρ))
    (h : ∀ σ, (∀ x, σ (ι x) = ι x) → G σ) : ∃ L : Subfield K, ∀ σ, (∀ x : L, σ (ι x) = ι x) ↔ G σ := by
  refine ⟨⨅ σ : {σ // G σ}, (σ.1.toRingHom.comp ι).eqLocusField ι, fun σ => ⟨fun k => ?_,
    fun g x => Subfield.mem_iInf.1 x.2 ⟨σ, g⟩⟩⟩
  have b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have f : {z | ∃ g, G g ∧ g (ι b.gen) = z}.Finite :=
    (Set.finite_range fun ι' : K →+* ℂ => ι' b.gen).subset fun z ⟨g, _, e⟩ => ⟨g.toRingHom.comp ι, e⟩
  have m : ∀ g : ℂ ≃+* ℂ, (∏ z ∈ f.toFinset, (X - C z)).map g.toRingHom = ∏ z ∈ f.toFinset.image g, (X - C z) :=
    fun g => by simp [Polynomial.map_prod, Finset.prod_image g.injective.injOn]
  have c : ∀ g n, G g → g ((∏ z ∈ f.toFinset, (X - C z)).coeff n) = (∏ z ∈ f.toFinset, (X - C z)).coeff n :=
    fun g n a => by
      have := m g
      rw [Finset.eq_of_subset_of_card_le (t := f.toFinset) (Finset.image_subset_iff.2 fun z hz =>
        let ⟨u, v, w⟩ := f.mem_toFinset.1 hz; f.mem_toFinset.2 ⟨_, mul _ _ v a, congrArg g w⟩)
        (Finset.card_image_of_injective _ g.injective).ge] at this
      exact (coeff_map g.toRingHom n).symm.trans (congrArg (coeff · n) this)
  have e : (∏ z ∈ f.toFinset, (X - C z)).map σ.toRingHom = ∏ z ∈ f.toFinset, (X - C z) := Polynomial.ext fun n => by
    obtain ⟨x, hx⟩ := (hE K ι).2 _ fun g a => c g n (h g a)
    rw [coeff_map, ← hx]
    exact k ⟨x, Subfield.mem_iInf.2 fun g => show g.1 (ι x) = ι x from hx ▸ c g n g.2⟩
  have := congrArg roots ((m σ).symm.trans e)
  rw [roots_prod_X_sub_C, roots_prod_X_sub_C, Finset.val_inj] at this
  obtain ⟨g, a, w⟩ := f.mem_toFinset.1 (this ▸ Finset.mem_image_of_mem σ
    (f.mem_toFinset.2 ⟨_, h (.refl ℂ) fun _ => rfl, rfl⟩))
  have q := b.algHom_ext (f := (σ.toRingHom.comp ι).toRatAlgHom) (g := (g.toRingHom.comp ι).toRatAlgHom) w.symm
  have := mul _ _ (h (σ.trans g.symm) fun x => g.symm_apply_eq.2 (DFunLike.congr_fun q x)) a
  rwa [show (σ.trans g.symm).trans g = σ from RingEquiv.ext fun x => by simp] at this

theorem height_map_2 {L : Type} [Field L] [NumberField L] (f : K →+* L) (x : K) : ht (f x) = ht x :=
  letI := f.toAlgebra; height_algebra_map x

theorem ultrascale_error_bounds (hW : weierstrass_reduction_condition_6) (p M : ℕ) (j : K) :
    0 ≤ cont_diff_and_polynomial_of_linear_generators p j ∧ normalized_j_radical_bound.prime_set_height (normalized_j_radical_bound.bounded_exceptional_primes (6 * p) M j) ≤ cont_diff_and_polynomial_of_linear_generators p j := by
  have e : ∀ w : HeightOneSpectrum (𝓞 K), (1 : ℝ) ≤ weighted_idempotent_presentation w := fun w => by exact_mod_cast ((hW K).1 w).1
  have f : {w | finite_place_order w j < 0}.Finite := (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun w h =>
    lt_of_not_ge fun z => (show finite_place_order w j < 0 from h).not_ge (neg_nonneg.2 (by
      rcases eq_or_ne (w.valuation K j) 0 with y | y
      · simp [y]
      · exact (WithZero.log_le_iff_le_exp y).2 z))
  have n : ∀ w : HeightOneSpectrum (𝓞 K), 0 ≤ (if finite_place_order w j < 0 ∧ finite_place_order w (6 * p : K) = 0 then weighted_idempotent_presentation w else 0 : ℝ) *
      log (Ideal.absNorm w.asIdeal) := fun w => by have := e w; positivity
  refine ⟨div_nonneg (finsum_nonneg n) (by positivity), div_le_div_of_nonneg_right (finsum_le_finsum
    (f.subset fun w h => by_contra fun z => h ?_) (f.subset fun w h => by_contra fun z => h ?_) fun w => ?_)
    (by positivity)⟩
  · exact finsum_eq_if.trans (if_neg fun y => z (neg_pos.1 y.2.1))
  · exact mul_eq_zero_of_left (if_neg fun y => z y.1) _
  · refine finsum_eq_if.trans_le ?_
    by_cases y : w ∈ normalized_j_radical_bound.bounded_exceptional_primes (6 * p) M j
    · have := normalized_j_radical_bound.finite_place_order_nat_eq_zero w y.1 (pow_one _).symm.dvd
      rw [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [if_pos y]
      exact le_mul_of_one_le_left (by positivity) ((e w).trans_eq (if_pos ⟨neg_pos.1 y.2.1, this⟩).symm)
    · exact (if_neg y).trans_le (n w)

theorem modular_height_self_bound (hW : weierstrass_reduction_condition_6) {A E p : ℕ} (H : GaloisImages_1.ExplicitBounds_1 A E) (p0 : p ≠ 0) {j a b : K} (ha : j = a ^ 3)
    (hb : j - 1728 = b ^ 2) (eventually_eq_of_equal_invariants : j ≠ 0) (derivation_coordinate_eq_sum : j ≠ 1728) : ht j ≤ 12 / 11 * (log p + 7 / 8 * ht j + cont_diff_and_polynomial_of_linear_generators p j) +
      A * (field_height_constant K + (1 + log (finrank ℚ K)) ^ E) + 10 ^ 4 := by
  have d : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h1 : ht (j / 1728) ≤ 12 / 11 * logarithmicRadical_1 (j / 1728) + A * (field_height_constant K + (1 + log (finrank ℚ K)) ^ E) :=
    (div_le_div_of_nonneg_right (H K (j / 1728) (div_ne_zero eventually_eq_of_equal_invariants (by norm_num))
      (mt (div_eq_one_iff_eq (by norm_num)).1 derivation_coordinate_eq_sum)) d.le).trans_eq (by rw [logarithmicRadical_1, field_height_constant]; field_simp)
  have h2 := normalized_j_radical_bound.height_le_prime_heights_add_log (M := 24) eventually_eq_of_equal_invariants derivation_coordinate_eq_sum (dvd_mul_right 6 p) (by omega) (by norm_num)
  have h3 := normalized_j_radical_bound.height_le_height_div_add_log j (n := 1728) (by norm_num)
  have h4 := (ultrascale_error_bounds hW p 24 j).2
  have h5 : normalized_j_radical_bound.exceptional_primes_1 (6 * p) j = ∅ := Set.eq_empty_of_forall_notMem fun w h => by
    have := h.2
    rw [hb, ha] at this
    simp only [normalized_j_radical_bound.finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul] at this
    omega
  rw [h5, normalized_j_radical_bound.prime_set_height, finsum_mem_empty, Nat.cast_mul, log_mul (by norm_num) (by positivity)] at h2
  have := log_le_sub_one_of_pos (x := 1728) (by norm_num)
  have := log_le_sub_one_of_pos (x := 6) (by norm_num)
  norm_num at h2 h3
  linarith

end PrimeValuations.J
