import P.ExistsQuarticThetaRelation_M07759
import P.EtaleSolutionProductRatio_M42107
import P.StableUnderFiberExtension_M64580
import P.CompressedLinearCombination_M54629
import P.ExistsRingMapsWithNilpotentImages_M10043
set_option autoImplicit false
noncomputable section

section
namespace is_admissible_matrix.ArithmeticMatrixTheory
theorem galois_correspondence_group_property : galois_equivariant_correspondence_growth.matrix_submodule_condition_26 := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have diagonal_exponent_le_add_one : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have term_le_of_neg_translate : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have eve_101 : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact diagonal_exponent_le_add_one _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact diagonal_exponent_le_add_one _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact term_le_of_neg_translate _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have analytic_at_of_local_condition : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 analytic_at_of_local_condition
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.riemann_theta_addition (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (diagonal_exponent_le_add_one Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (term_le_of_neg_translate Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.riemann_theta_addition (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (diagonal_exponent_le_add_one 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (term_le_of_neg_translate (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (term_le_of_neg_translate (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ eta_100 c := multiplier_one (Γ := Γ) ▸ (multiplier_le_cubic one_ne_zero c0).2 c1
  have Q : ApproximateQuadraticForm (fun a => eta_100 (ψ a)) (eta_100 c + eta_100 c) := ⟨add_nonneg cp cp,
    fun a => congrArg eta_100 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [val_131, h0, c0] using (multiplier_le_cubic (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [val_131, h0, c0] using (multiplier_le_cubic (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have valuation_extension_of_approximation : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' valuation_extension_of_approximation le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' valuation_extension_of_approximation le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n vector_submodule_of_matrix h1 h2 hm => ?_⟩
  · rw [← multiplier_le_cubic (h0 _) (by simp [h0, c0]), val_131 (by simp [c0]) (h0 _), matrix_bounds_of_pow c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, eve_101]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← multiplier_le_cubic (by simp [h0]) (by simp [h0, c0]), val_131 (by simp [c0]) (h0 _), matrix_bounds_of_pow c0, matrix_bounds_of_pow (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.exi_106.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← multiplier_le_cubic (h0 _) (by simp [h0, c0]), val_131 (by simp [c0]) (by simp [h0]), matrix_bounds_of_pow c0, matrix_bounds_of_pow (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have constantZero_1 : B ≠ 0 := (zero_lt_one.trans_le vector_submodule_of_matrix).ne'
    have bp : 0 ≤ eta_100 B := multiplier_one (Γ := Γ) ▸ (multiplier_le_cubic one_ne_zero constantZero_1).2 vector_submodule_of_matrix
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → eta_100 (ψ a) ≤ eta_100 B ∧ -eta_100 (ψ a) ≤ eta_100 B := fun a h => by
      have := (multiplier_le_cubic one_ne_zero (mul_ne_zero constantZero_1 (h0 a))).2 h.2
      rw [multiplier_one, val_131 constantZero_1 (h0 a)] at this
      exact ⟨(multiplier_le_cubic (h0 a) constantZero_1).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have eval_eq_zero_of_aeval_eq_zero_of_indep := mul_ne_zero constantZero_1 c0
    constructor
    · rw [← multiplier_le_cubic (h0 _) (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep), matrix_bounds_of_pow eval_eq_zero_of_aeval_eq_zero_of_indep, val_131 constantZero_1 c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.pol_100 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← multiplier_le_cubic one_ne_zero (mul_ne_zero (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep) (h0 _)), multiplier_one, val_131 (pow_ne_zero _ eval_eq_zero_of_aeval_eq_zero_of_indep) (h0 _),
        matrix_bounds_of_pow eval_eq_zero_of_aeval_eq_zero_of_indep, val_131 constantZero_1 c0]
      have := Q.exi_106.pol_100 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end is_admissible_matrix.ArithmeticMatrixTheory
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
variable {g r M : ℕ}
theorem uniform_valuation_exponent (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, lattice_span_locus_mono (M * L) c₀ T a ∈ A) →
    (∀ k, not_mem_of_residue_relations (2 * (M * L)) k ∈ A ∧ ν (not_mem_of_residue_relations (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (power_series_order_ideal g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : IntegralLieBracketBasis (g + r), ∃ m : IntegralLieBracketBasis g, ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) ≠ 0) →
    (∀ c, ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) ≤ B) →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (a : IntegralLieBracketBasis (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (lattice_span_locus_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : IntegralLieBracketBasis g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := by
  obtain ⟨e, h_arg_3865, tr⟩ := ArithmeticMatrixTheory.galois_correspondence_group_property
  refine ⟨3 * ((e + 2) * e), by rw [h_arg_3865], ?_⟩
  clear h_arg_3865
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB eval_det_mul_det_mem projective_filtration_family mul exi_200 nz height_linear_forms_le ⟨U, ⟨⟨U₀, dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas⟩, complex_submonoid⟩, lo⟩ a n hn
  have analytic_at_of_local_condition : 0 < M * L := Nat.mul_pos hM hL
  have S := even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ hT n0
  have co := weighted_presentation_cancel hM hL c₀ T
  generalize lattice_span_locus_mono (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have h_lt_43 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : IntegralLieBracketBasis (g + r) → Γ := fun a => ν (u a)
  have finite_type_countable_fibre_relations : ∀ {a b k}, u a = not_mem_of_residue_relations (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (projective_filtration_family k).1 _ (eval_det_mul_det_mem b), (projective_filtration_family k).2, one_mul]
  have red : ∀ (a : IntegralLieBracketBasis (g + r)) (m : IntegralLieBracketBasis g), ∃ c : power_series_order_ideal g → Fin 4, φ (a + l • det_rename_update_eq_update_row m) = φ (a + l • det_rename_update_eq_update_row fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (finite_type_countable_fibre_relations (S.eve_101 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, update_add_span_eq_add_multiple, extend_zsmul]; module
  choose cm commute_adjoin_of_commute_pow using fun a : IntegralLieBracketBasis (g + r) => Finite.exists_max fun c : power_series_order_ideal g → Fin 4 => φ (a + l • det_rename_update_eq_update_row fun i => ((c i : ℕ) : ℤ))
  let ψ : IntegralLieBracketBasis (g + r) → Γ := fun a => φ (a + l • det_rename_update_eq_update_row fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : IntegralLieBracketBasis (g + r)) (m : IntegralLieBracketBasis g), φ (a + l • det_rename_update_eq_update_row m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (commute_adjoin_of_commute_pow a c)
  have mem_102 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show det_rename_update_eq_update_row (r := r) (0 : IntegralLieBracketBasis g) = 0 from (extend_integral_presentation r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (stable_under_fiber_extension o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := height_linear_forms_le (o, fun i => ⟨q * cm ((-(4 * l)) • up (stable_under_fiber_extension o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [h_lt_43, mul_smul, ← extend_zsmul, ← h_lt_43]
    rfl
  have wei_121 : (-(4 * l)) • up (g := g) (stable_under_fiber_extension (none : analytic_index_space r)) = 0 :=
    ext_of_block_eq (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, stable_under_fiber_extension])
  obtain ⟨-, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := tr _ _ Γ (l • extend_integral_presentation r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have number_field_polynomial_data_2 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (eval_det_mul_det_mem a) (eval_det_mul_det_mem b)) (eval_det_mul_det_mem c)) (eval_det_mul_det_mem d), by
          rw [mul _ (mul_mem (mul_mem (eval_det_mul_det_mem a) (eval_det_mul_det_mem b)) (eval_det_mul_det_mem c)) _ (eval_det_mul_det_mem d), mul _ (mul_mem (eval_det_mul_det_mem a) (eval_det_mul_det_mem b)) _ (eval_det_mul_det_mem c),
            mul _ (eval_det_mul_det_mem a) _ (eval_det_mul_det_mem b)]⟩
      obtain ⟨i, hi⟩ := exi_200 _ (number_field_polynomial_data_2 a b c d).1 _ (fun i => mul_mem (projective_filtration_family _).1 (number_field_polynomial_data_2 _ _ _ _).1) (S.riemann_theta_addition a b c d y h)
      rw [(number_field_polynomial_data_2 _ _ _ _).2, mul _ (projective_filtration_family _).1 _ (number_field_polynomial_data_2 _ _ _ _).1, (projective_filtration_family _).2, one_mul, (number_field_polynomial_data_2 _ _ _ _).2, mul_smul] at hi
      exact ⟨weighted_product_bound i, hi⟩, le, fun a => ⟨_, rfl⟩, wei_121 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := dedekind_valuation_condition_1.2 m
      choose k hk using h
      have := lo _ (matrix_inv_and_det_derivative_formulas c hc)
      rw [← co, wei_121, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • det_rename_update_eq_update_row _
      rw [← extend_zsmul, ← extend_zsmul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have map_zeta_ratio_inv_action : 1 ≤ K * B := one_le_mul hK hB
  have local_property_of_uniform_presentations : ∀ o, ψ ((-(4 * l)) • up (stable_under_fiber_extension o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (stable_under_fiber_extension o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ map_zeta_ratio_inv_action)), by
      obtain ⟨c, hc⟩ := complex_submonoid o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((mem_102 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • det_rename_update_eq_update_row _ = _
      rw [extend_zsmul, ← hl']; module⟩
  have e1 : ∀ i : Fin r, stable_under_fiber_extension (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [stable_under_fiber_extension, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (stable_under_fiber_extension (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine ext_of_block_eq (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, stable_under_fiber_extension, a1, h.ne]
    · simp [up, stable_under_fiber_extension, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := integral_base_of_positive_level r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ map_zeta_ratio_inv_action)) (fun i => e1 i ▸ local_property_of_uniform_presentations _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ local_property_of_uniform_presentations _
      · rw [add_comm]; exact e2 i' i h ▸ local_property_of_uniform_presentations _) (by simpa [hN'] using hn)
  have component_mul_projection_apply : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [up_sum_smul fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [component_mul_projection_apply] at s1 s2
  have sh : ∀ m : IntegralLieBracketBasis g, φ (N • a + l • det_rename_update_eq_update_row m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • det_rename_update_eq_update_row m) := fun m => by
    obtain ⟨k, hk⟩ := exists_phase_of_lattice_shift S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • det_rename_update_eq_update_row m + (2 * (2 * l)) • det_rename_update_eq_update_row (thi_100 a))
    refine Eq.trans (congrArg φ ?_) ((finite_type_countable_fibre_relations hk).trans (finite_type_countable_fibre_relations (S.eve_101 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', exists_sum_variables_mul a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := matrix_submodule_bound_combined a N
  have is_compatible_lie_extension : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ map_zeta_ratio_inv_action ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero is_compatible_lie_extension
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(mem_102 a).trans (le_of_pow_le_pow_left₀ is_compatible_lie_extension zero_le' (mul_vec_eq_zero_of_det_ne_zero.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' is_compatible_lie_extension).1 (s2.trans ((mul_le_mul' le_rfl determinant_product_equations_of_pos).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
theorem uniform_valuation_subring_bound (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) ≤ B) →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (a : IntegralLieBracketBasis (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (lattice_span_locus_mono (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : IntegralLieBracketBasis g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := by
  obtain ⟨e, h_arg_3865, h⟩ := uniform_valuation_exponent auxiliary_polynomial_substitution_1
  refine ⟨e, h_arg_3865, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have analytic_at_of_local_condition : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [extend_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding has_normalized_inverse_data Int_100 ist_100)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem char_zero_specialization (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : is_admissible_complex_matrix g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, finite_place_sum T (N * ξ i) X (2 ^ X)) → w ≠ 0 → finite_place_sum T w 1 1 → 0 < D →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, ∃ f, ClosedProjectiveEmbedding f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : IntegralLieBracketBasis (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = lattice_span_locus_mono L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ mem_valuation_subring_of_over T ∧ finite_place_sum T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, h_arg_3865, exists_uniform_exponent_for_matrix_coefficients⟩ := uniform_valuation_subring_bound auxiliary_polynomial_substitution_1
  obtain ⟨e', h_arg_12938, gb⟩ := uniform_valuation_exponent auxiliary_polynomial_substitution_1
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [h_arg_3865, h_arg_12938], ?_⟩
  clear h_arg_3865 h_arg_12938
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx is_compatible_lie_extension h_arg_234 hξ wei_121 hw padic_field_derivation ⟨U, hU, inv⟩ hY L a y hL ha hy
  have augmented_inverse_family : j w ≠ 0 := (map_ne_zero j).2 wei_121
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = eval_int_mv_polynomial (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have exists_symplectic_action_with_shift : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have evr_100 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O exists_symplectic_action_with_shift)).2 (scalar_extension_condition_1.valuation_nat_le_one _ N)
    have blm_100 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O augmented_inverse_family)).2 ((O.valuation_le_one_iff _).2 h2))
    have def_100 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O exists_symplectic_action_with_shift), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact exists_uniform_exponent_for_matrix_coefficients g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ evr_100) blm_100) (fun c => hx c ▸ (def_100 _).trans
        ((le_self_pow₀ evr_100 padic_field_derivation.ne').trans (le_mul_of_one_le_right' blm_100))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, lie_generators_eq_smul⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O augmented_inverse_family) X), mul_one, ← map_pow,
        ← map_pow j, ← lie_generators_eq_smul, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (scalar_extension_condition_1.valuation_eval_le_pow_1 evr_100 def_100 (scalar_extension_condition_1.level_subgroup.analytic_composition_bound _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hle_121 : e' * (r ^ 2 + 1) = E' at hY
  have coordinate_hermitian_representation : (2 * N) ^ Y * w ^ Y * y ∈ mem_valuation_subring_of_over T := scalar_extension_condition_1.mem_valuation_intersection_iff.2 fun O hO => by
    obtain ⟨O, rfl⟩ := ArithmeticMatrixTheory.exists_valuation_subring_comap j O
    have h2 : j w ∈ O := scalar_extension_condition_1.mem_valuation_intersection_iff.1 hw.1 _ hO
    have := (vb O (fun i => scalar_extension_condition_1.mem_valuation_intersection_iff.1 (hξ i).1 _ hO) h2 _ r (sum_abs_zsmul_le M ha)).1
    rw [lattice_span_scale_cancel hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (compressed_linear_combination (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (compressed_linear_combination (pos O exists_symplectic_action_with_shift) (scalar_extension_condition_1.valuation_nat_le_one _ N) (show D * E ≤ Y by omega)))
      (compressed_linear_combination (pos O augmented_inverse_family) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨coordinate_hermitian_representation, mul_mem hw.1 coordinate_hermitian_representation, fun φ ρ r1 r2 => ?_⟩
  by_cases pair_eq_code_of_equality : val φ w = 0
  · rw [scalar_extension_condition_1.residue_congr_mul φ hw.matrix_relation_of_mem (scalar_extension_condition_1.mem_field_of_mem_valuation_set coordinate_hermitian_representation), pair_eq_code_of_equality, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := valuation_subring_intersection_criterion (j.comp (divisor_section_space_1 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.matrix_relation_of_mem⟩ augmented_inverse_family
    (by rwa [← scalar_extension_condition_1.val_of_cross_mul])
  replace hψ : ∀ b ∈ divisor_section_space_1 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (scalar_extension_condition_1.val_of_cross_mul φ hb).symm⟩
  have analytic_at_of_local_condition : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : divisor_section_space_1 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : IntegralLieBracketBasis (g + r), lattice_span_locus_mono (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : IntegralLieBracketBasis g, 1 ≤ O.valuation (lattice_span_locus_mono (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => scalar_extension_condition_1.valuation_eq_one_of_inv_mem_1 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, scalar_extension_condition_1.rat_cast_mem T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).matrix_relation_of_mem⟩) (h1 ⟨w, hw.matrix_relation_of_mem⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N is_compatible_lie_extension.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      scalar_extension_condition_1.valuation_eq_one_of_inv_mem_1 augmented_inverse_family (h1 ⟨w, hw.matrix_relation_of_mem⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have eval_det_mul_det_mem : ∀ a, lattice_span_locus_mono (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_mem_1825 : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => scalar_extension_condition_1.mem_divisor_space_of_nat_mul_mem is_compatible_lie_extension (hξ i).matrix_relation_of_mem
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 pair_eq_code_of_equality
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_le_6287 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (ist_100 X) (one_le_pow₀ r1)
  have h_le_977 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (scalar_extension_condition_1.valuation_aeval_le φ is_compatible_lie_extension (h_mem_1825 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, omega_inl, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_le_4920 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_le_6287 padic_field_derivation.ne').trans (le_mul_of_one_le_left (by positivity) (ist_100 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ omega_inl))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_le_6287.trans h_le_4920)) eval_det_mul_det_mem (fun k => by
      have projective_filtration_family := mem _ fun O _ _ => even_level_value_mem_valuation_ring analytic_at_of_local_condition k O
      exact ⟨projective_filtration_family, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← scalar_extension_condition_1.valuation_bound_of_curve_expansion ψ projective_filtration_family, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, scalar_extension_condition_1.val_100]) (by positivity))⟩)
    (fun p hp q hq => by simp only [scalar_extension_condition_1.residue_congr_mul ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, scalar_extension_condition_1.residue_congr_mul ψ (natCast_mem A _) hp, scalar_extension_condition_1.val_nat_cast,
        scalar_extension_condition_1.place_val_linear_combination ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, eval_det_mul_det_mem _⟩,
        (scalar_extension_condition_1.val_of_cross_mul ψ (eval_det_mul_det_mem _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_mem_1825 _)).2]; exact (h_le_977 _).trans h_le_4920)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, lie_generators_eq_smul⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) lie_generators_eq_smul
      simp only [scalar_extension_condition_1.residue_congr_mul φ (h_mem_1825 _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ h_mem_1825 f), scalar_extension_condition_1.place_aeval φ h_mem_1825, scalar_extension_condition_1.valuation_bound_of_curve_expansion φ hw.matrix_relation_of_mem, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_mem_1825 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_le_6287 h_le_977⟩ _ r (sum_abs_zsmul_le M ha)).1
  have shi_101 := eval_det_mul_det_mem ((M : ℤ) • a)
  rw [lattice_span_scale_cancel hM, ← hy] at this shi_101
  rw [hle_121, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have isa_101 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ divisor_section_space_1 T := mul_mem hw.matrix_relation_of_mem (mul_mem (natCast_mem _ _) (pow_mem hw.matrix_relation_of_mem Y))
  rw [← (hψ _ (mul_mem hw.matrix_relation_of_mem (scalar_extension_condition_1.mem_field_of_mem_valuation_set coordinate_hermitian_representation))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, scalar_extension_condition_1.residue_congr_mul ψ (hψ _ isa_101).1 shi_101, (hψ _ isa_101).2, scalar_extension_condition_1.residue_congr_mul φ hw.matrix_relation_of_mem (mul_mem (natCast_mem _ _)
    (pow_mem hw.matrix_relation_of_mem Y)), scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ _) (pow_mem hw.matrix_relation_of_mem Y), scalar_extension_condition_1.valuation_bound_of_curve_expansion φ hw.matrix_relation_of_mem, scalar_extension_condition_1.val_nat_cast, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_arg_234) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_le_6287
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding has_normalized_inverse_data Int_100 ist_100)
open SiegelGeometry.weighted_degree_sequence_condition.I (polynomial_bounds_prod)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem finite_field_condition_of_height (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (aut : F.zilber_pink_height_bound_13) : bounded_generators_of_intermediate_field := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ h_loc_3537 hm₀ _
  classical
  have M0 := level_pos lv
  obtain ⟨E, h_arg_3865, hE⟩ := char_zero_specialization auxiliary_polynomial_substitution_1 r
  let valuation_cutoff_1 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (is_admissible_complex_matrix g r M) + g + X) * E
  let q := Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))
  have index_scale : PolynomialMatrix_4.period_lattice _ valuation_cutoff_1 := ((((((((PolynomialMatrix_4.period_lattice.const 2).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add ((PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add (PolynomialMatrix_4.period_lattice.const 1)).add
    (PolynomialMatrix_4.period_lattice.const _)).add (PolynomialMatrix_4.period_lattice.const g)).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul (PolynomialMatrix_4.period_lattice.const E))
  have evr_100 := (PolynomialMatrix_4.period_lattice.const 32).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow 2)
  have blm_100 := (PolynomialMatrix_4.period_lattice.const (8 * M ^ 2)).mul (evr_100.pow q)
  obtain ⟨c, h_arg_6863, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| (((((index_scale.add (PolynomialMatrix_4.period_lattice.const 1)).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul index_scale)).add ((((PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add (PolynomialMatrix_4.period_lattice.const 3)).mul
    index_scale)).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul (evr_100.mul (blm_100.mul blm_100)))).add ((PolynomialMatrix_4.period_lattice.const (m + 1)).add ((PolynomialMatrix_4.period_lattice.const 2).mul
      ((((PolynomialMatrix_4.period_lattice.const 4).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).pow (g + g)).mul ((((PolynomialMatrix_4.period_lattice.const 8).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add (PolynomialMatrix_4.period_lattice.const 1)).pow r))))
  have h_loc_22430 := differentiable_function_integral_estimate.R.card_admissible_matrices_le hB₀ hg₀ hr₀ h_loc_3537
  have h_le_6090 : q ≤ PolynomialMatrix_4.E 2 R₀ := differentiable_function_integral_estimate.R.card_index_product_le (hB₀.E 1) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hB₀ hg₀ hr₀)
  refine ⟨c, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hB₀ ?_) (by norm_num); rw [h_arg_6863, h_arg_3865]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)), ?_⟩
  clear h_arg_6863 h_arg_3865 h_loc_22430 h_le_6090
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨log_product_ratio_le_matrix_bound, local_congruence_of_intertwining, ⟨Q, sQ, complex_auxiliary_function_1⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, power_growth_estimate_of_le_pow, specialize_integer_variables, map_partial_sum⟩, ok⟩
  have c1 := hc X log_product_ratio_le_matrix_bound
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have analytic_at_of_local_condition := odd.pos
  obtain ⟨definable_coordinate_bounds, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have wei_121 : w ≠ 0 ∧ finite_place_sum T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨local_congruence_of_intertwining.basis.1.ne_zero 0, finite_place_sum.exists_complex_lattice_realization 0⟩, ⟨one_ne_zero, finite_place_sum.tendsto_of_flat_valuation_transfer.mono zero_le_one le_rfl⟩]
  let U : Bool → IntegralLieBracketBasis (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have exists_subst_hom_preserving_constant : ∀ b, cond b G.T' G.T ∈ theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = lattice_span_locus_mono l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (map_partial_sum c).1, fun a => (sU a).1⟩, ⟨s2, power_growth_estimate_of_le_pow, fun c => (map_partial_sum c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : PolarizedPeriodData l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (exists_subst_hom_preserving_constant b).1 (exists_subst_hom_preserving_constant b).2.1 _ L T ξ G.j
    _ w N X _ (valuation_cutoff_1 X) (exists_subst_hom_preserving_constant b).2.2.1 local_congruence_of_intertwining.pos local_congruence_of_intertwining.le local_congruence_of_intertwining.hs wei_121.1 wei_121.2 (by omega)
    (by simpa only [← complex_auxiliary_function_1] using dimension_bound_of_coordinate_transform ty sQ le_rfl b) le_rfl l a _ analytic_at_of_local_condition (sum_abs_period_tail_le ha) ((exists_subst_hom_preserving_constant b).2.2.2 a)
  generalize valuation_cutoff_1 X = Y at hU c1
  have hermitian_lie_basis_element : ∀ k, G.ζ l k ∈ mem_valuation_subring_of_over T := fun k => scalar_extension_condition_1.mem_valuation_intersection_iff.2 fun O _ => by
    obtain ⟨O, rfl⟩ := ArithmeticMatrixTheory.exists_valuation_subring_comap G.j O
    exact ValuationSubring.mem_comap.2 (definable_coordinate_bounds k ▸ even_level_value_mem_valuation_ring analytic_at_of_local_condition k O)
  have int : ∀ b a, PolarizedPeriodData l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ mem_valuation_subring_of_over T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (scalar_extension_condition_1.generator_mem_1 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (matrix_submodule T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | PolarizedPeriodData l a} ∪ G.U' l '' {a | PolarizedPeriodData l a})
  have submodule_size_bound : ∀ E : IntermediateField (matrix_submodule T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, scalar_extension_condition_1.mem_matrix_submodule T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have is_compatible_lie_extension : (N : L) ≠ 0 := Nat.cast_ne_zero.2 local_congruence_of_intertwining.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × IsRationalIsomorphismWithDenominators g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if PolarizedPeriodData l (exists_polynomial_circuit_coefficients p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (exists_polynomial_circuit_coefficients p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (matrix_submodule T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, definable_coordinate_bounds, definable_coordinate_bounds, MatrixSpecialization.residue_factor_eq_pow, MatrixSpecialization.residue_factor_eq_pow, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, PolarizedPeriodData l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := exists_polarized_phase analytic_at_of_local_condition (even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ (exists_subst_hom_preserving_constant b).1 (exists_subst_hom_preserving_constant b).2.1) ha
        rw [← definable_coordinate_bounds, ← (exists_subst_hom_preserving_constant b).2.2.2, ← (exists_subst_hom_preserving_constant b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero wei_121.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero is_compatible_lie_extension)))
          (pow_ne_zero _ wei_121.1)) (mul_assoc w _ _ ▸ submodule_size_bound E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ is_compatible_lie_extension (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (submodule_size_bound (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have fd : FiniteDimensional (matrix_submodule T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨hermitian_lie_basis_element, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨local_property_of_uniform_presentations.ne'⟩
    have pr := MatrixSpecialization.ex_one_div_is_primitive_root local_property_of_uniform_presentations
    have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (matrix_submodule T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | PolarizedPeriodData l a} ∪ G.U' l '' {a | PolarizedPeriodData l a})
    have e : G.K l T ξ = K.restrictScalars (matrix_submodule T) := by
      rw [IntermediateField.adjoin_adjoin_left, PlaneCurveParametrizationData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_finite_64 : FiniteDimensional (matrix_submodule T) K := fd
    have transform_generated_degree : FiniteDimensional E K := Module.Finite.right (matrix_submodule T) E K
    have rk := MatrixSpecialization.exists_rank_bound_of_valuation_le (D := Fin (32 * l ^ 2) × ideal_tuple_condition g r M l × ideal_tuple_condition g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = exists_ring_maps_with_nilpotent_images c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := MatrixSpecialization.exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 auxiliary_polynomial_substitution_1 lv analytic_at_of_local_condition s1 n1 (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := theta_evaluation_galois_compatibility      uniform_points_of_local_bounds_2 auxiliary_polynomial_substitution_1 lv analytic_at_of_local_condition s2 power_growth_estimate_of_le_pow (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, definable_coordinate_bounds, MatrixSpecialization.residue_factor_eq_pow, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (matrix_submodule T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have evr_100 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have blm_100 : Fintype.card (ideal_tuple_condition g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left evr_100 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (local_congruence_of_intertwining.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul evr_100 (Nat.mul_le_mul blm_100 blm_100)))
  · intro l' hl'
    obtain ⟨pairing_mul_vec_eq_dot, h_arg_12139⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right analytic_at_of_local_condition
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [definable_coordinate_bounds, pairing_mul_vec_eq_dot, not_mem_of_residue_relations, not_mem_of_residue_relations]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, polarized_nat_smul ha p, G.j.injective (by rw [(sU _).1, (h_arg_12139 _).1, lattice_span_scale_cancel p0])⟩))
    · exact sub _ (.inr ⟨_, polarized_nat_smul ha p, G.j.injective (by rw [(sU _).2, (h_arg_12139 _).2, lattice_span_scale_cancel p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (local_congruence_of_intertwining.hs i).mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).le (by omega))
    · refine finite_place_sum.mono (D := 0) (B := 1) ⟨hermitian_lie_basis_element 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (ist_100 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← scalar_extension_condition_1.valuation_bound_of_curve_expansion φ (scalar_extension_condition_1.mem_field_of_mem_valuation_set (hermitian_lie_basis_element 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, definable_coordinate_bounds, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, map_one]), scalar_extension_condition_1.val_100]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (by omega))
      · exact finite_place_sum.exists_bounded_local_ideal_expansion (by positivity)
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
