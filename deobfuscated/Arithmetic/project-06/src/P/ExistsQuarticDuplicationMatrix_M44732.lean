module
public import P.LargeDegreePowerBounds_M57827
public import P.EventuallyConstantAdjoinOfUltralimit_M89702

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace PrimeValuations.J
open H

theorem prime_parameter_growth_estimate {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (exists_preimage_of_mem_degree_zero : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (shifted_commutator_sandwich_eq_zero : p ^ (1 / 4 : ℝ) ≤ k) (mul_106 : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (padic_field_derivation : 0 < D)
    (DomainScaleBound : D ≤ 360 * d) (h0 : 0 ≤ h) (h_ne_zero_341 : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := large_degree_power_bounds hB (by omega) (by push_cast; linarith) hp
  have vector_submodule_of_matrix : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ vector_submodule_of_matrix).trans hp
  have com_109 := (one_le_rpow p1 (by norm_num)).trans shifted_commutator_sandwich_eq_zero
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 padic_field_derivation
  have d0 : 0 < d := by linarith
  have has_maximal_galois_displacement : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have matrix_submodule_bound_combined := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans shifted_commutator_sandwich_eq_zero
  rw [e] at matrix_submodule_bound_combined h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have differential_field_condition_11 : B ≤ B ^ 2 := le_self_pow₀ vector_submodule_of_matrix two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact DomainScaleBound.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ com_109 two_ne_zero).trans mul_106)
  have le_one_sub_inv_mul : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) has_maximal_galois_displacement) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans com_109)
  refine app_100 (r := √k) (D := D) hB exists_preimage_of_mem_degree_zero AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le matrix_submodule_bound_combined)) h0 h_ne_zero_341 (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have evr_100 : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have blm_100 : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add evr_100 blm_100) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have evr_100 : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) vector_submodule_of_matrix).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans matrix_submodule_bound_combined))
    have blm_100 : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ vector_submodule_of_matrix three_ne_zero)) hd
    have def_100 := mul_le_mul_of_nonneg_right blm_100 h0
    have par_102 := mul_le_mul_of_nonneg_right mul_106 h_ne_zero_341
    refine (mul_le_mul_of_nonneg_right evr_100 h_ne_zero_341).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le com_109))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : residue_ring_mod_nat p}

theorem exists_modular_discriminant_index (hE : Ext) (S : ComplexityInterpretation ι τ φ) : ∃ j, ι j = modular_discriminant τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [map_modular_discriminant r, a]

theorem exists_quartic_duplication_matrix (hW : weierstrass_reduction_condition_6) (hE : Ext) (hS : FilteredValuationUnit) (hC : FilteredMatrixExpansion) (hA : number_field_prime_hypothesis_1) (hI : Moc_101) {A E d : ℕ}
    (H : GaloisImages_1.ExplicitBounds_1 A E) (h_le_8046 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ exists_integral_regular_representation φ) (hK : finrank ℚ K ≤ 60 * d) (S : ComplexityInterpretation ι τ φ) (ce : admissible_field_set p τ) {j : K}
    (hj : ι j = modular_discriminant τ) (hϖ : p * cont_diff_and_polynomial_of_linear_generators p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := exists_prescribed_fraction_prefix τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := exists_number_field_realizing_root ι (a := j) three_ne_zero ((j_invariant_eq_lambda P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := exists_number_field_realizing_root ι₁ (a := f₁ j - 1728) two_ne_zero
    ((modular_discriminant_sub_eq_sq P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := nor_100 ι₂ hE (fun σ => preserves_edge_data σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := normalized_weights_of_correspondence hS S.cm u.1 r
    obtain ⟨c', k'⟩ := normalized_weights_of_correspondence hS S.cm v.1 r'
    have t := bounded_correspondence_trans r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : ComplexityInterpretation (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := exists_modular_discriminant_index hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, wed_100⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have valuation_int_eq_one_of_not_dvd_1 : i = u ^ 3 := inj (by rw [map_pow, hi, hu, j_invariant_eq_lambda])
  have exists_uniform_adjoint_residual_bound : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, wed_100, ← modular_discriminant_sub_eq_sq, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← height_map_2 (f₂.comp f₁), ← e, (hW K₂).2.2.1, height_map_2] at hϖ
  have inst_normalized_inverse_data_linear := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := ht_nonneg_of_number_field i
  refine prime_parameter_growth_estimate (d := d) (k := exists_integral_regular_representation φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (ultrascale_error_bounds hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i h_le_8046 hi S' ce (Nat.cast_le.1 h) hL)
    (modular_height_self_bound hW H (by omega) valuation_int_eq_one_of_not_dvd_1 exists_uniform_adjoint_residual_bound (valuation_int_eq_one_of_not_dvd_1 ▸ pow_ne_zero _ fun z => (map_c_four_cube_ne_c_six_sq S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (exists_uniform_adjoint_residual_bound ▸ pow_ne_zero _ fun z => (map_c_four_cube_ne_c_six_sq S.cm).2 (by rw [← wed_100, z, map_zero]))))
    (hI p L _ _ φ i h_le_8046 hi S' ce)
  · rw [exists_integral_regular_representation, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem projection_family_of_valuation_transfer (hW : weierstrass_reduction_condition_6) (hE : Ext) (hS : FilteredValuationUnit) (hC : FilteredMatrixExpansion) (hT : zmod_finset_condition) (hM : valuation_tuple_compatibility) (hD : Dual) (hP : idempotent_transform_condition)
    (hA : number_field_prime_hypothesis_1) (hI : Moc_101) : GaloisImages_1.PolynomialProjectionFamily := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have vector_submodule_of_matrix : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : residue_ring_mod_nat p), finrank ℚ K ≤ 60 * finrank ℚ F →
        ComplexityInterpretation ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have h_le_8046 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨h_le_8046, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ h_le_8046 S₀
    have k : ∀ φ : residue_ring_mod_nat p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ exists_integral_regular_representation φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right vector_submodule_of_matrix (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold exists_integral_regular_representation; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [exists_integral_regular_representation, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast power_growth_estimate_of_le_pow
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @exists_quartic_duplication_matrix p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H h_le_8046 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := exists_modular_discriminant_index hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', h_mem_2274, x, d⟩ := hD p K ι τ φ h_le_8046 S y ce
      obtain ⟨j', hj'⟩ := exists_modular_discriminant_index hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j h_le_8046 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' h_mem_2274 hj' (((hP p K ι τ' j' h_le_8046 hj').2 τ j _ hj (off_diag_pair_le_neg_one x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j h_le_8046 hj).1 φ S y).trans (by gcongr; linarith [ht_nonneg_of_number_field j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h_le_8046, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p h_le_8046 cm
    have : GaloisImages_1.ContainsSpecialLinear_1 W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨h_le_8046, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p h_le_8046 cm).2 z
      show GaloisImages_1.serre_uniformity_at_prime W p ∧ ¬GaloisImages_1.is_surjective_mod_prime W p from w (k K ι τ φ u v).1
    tauto

end PrimeValuations.J
