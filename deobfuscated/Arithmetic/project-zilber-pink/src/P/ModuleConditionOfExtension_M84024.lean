import P.PairedRepresentationBounds_M36061
import P.EtaleSolutionProductRatio_M42107
import P.ValuationBoundWeightedFamily_M05512
import P.ExSumLeSum_M90310
import P.ValueDirectSumGeLogCard_M11649
import P.DeterminantProductEquationsAdd_M81163
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.ArithmeticMatrixTheory
theorem correspondence_group_condition : galois_equivariant_correspondence_growth.matrix_realization_condition := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem uniform_ordered_valuation_bound (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : matrix_realization_condition) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, lattice_span_locus_mono (M * L) c₀ T a ∈ A) →
    (∀ k, not_mem_of_residue_relations (2 * (M * L)) k ∈ A ∧ ν (not_mem_of_residue_relations (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (power_series_order_ideal g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : IntegralLieBracketBasis (g + r), ∃ m : IntegralLieBracketBasis g, ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) ≠ 0) →
    (∀ c, ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) ≤ B) →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (a : IntegralLieBracketBasis (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (lattice_span_locus_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : IntegralLieBracketBasis g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := by
  obtain ⟨e, eval_zero_combination_eq_sq, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open is_admissible_matrix.complex_span_of_rational_vectors (eigenvalue_valuation_eq_of_integral_left_mul sum_sq_norm_inner_matrix_mul_vec_eq Pad_200)
open SiegelGeometry.scalar_extension_condition_1 (Int_100)
variable {g r M : ℕ}
theorem number_field_matrix_criterion_of_extension : complex_span_of_rational_vectors.Ext → PointedDifferentialAlgebra.matrix_field_compatibility := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, combine_algebra_blocks, gc⟩, -, lift_compatibility_of_intertwining, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.field_tower_polynomial_criterion.1
  have B := combine_algebra_blocks g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.exists_independent_descent σ (by
    rw [SiegelGeometry.CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : GermExpressionBound (g + r), laurent_series_compatible ε ∧ congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests ε.1) 1 ∧ arithmeticAction_1 γ.1 T₁ = arithmeticAction_1 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.symplectic_phase_eq γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, CompatibleRealComplexCoordinates.neg_congruent_one_of_congruent_neg_one a, (CompatibleRealComplexCoordinates.arithmetic_action_neg_1 _ _).symm⟩
  have dot_product_singleton_words : ConjugateLiftConditions σ T (arithmeticAction_1 ε.1 T₁) fun N => ε.1 * u N := ((lift_compatibility_of_intertwining g r).1 _ _ _ _ m).2.1 _ _ _
    ((lift_compatibility_of_intertwining g r).2 ε e0 (scaled_corrections_mem_valuation_subring.congruent_of_dvd (G.field_tower_polynomial_criterion.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ dot_product_singleton_words⟩
theorem finite_coordinate_criterion_of_extension : complex_span_of_rational_vectors.Ext → complex_span_of_rational_vectors.number_field_matrix_condition_37 := by
  rintro ⟨-, -, -, -, -, ⟨-, evr_100, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, eval_zero_combination_eq_sq, gb⟩ := uniform_ordered_valuation_bound CompatibleRealComplexCoordinates.ultralimit_number_field_valuation_condition ArithmeticMatrixTheory.correspondence_group_condition
  replace eval_zero_combination_eq_sq : e ≤ R₀ := eval_zero_combination_eq_sq.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (power_series_order_ideal g → Fin 2) + (g + 1)) * e, (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((evr_100 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => ν (![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2)
  obtain ⟨R, projection_relations_vanish⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2) := ⟨_, rfl⟩
  rw [← projection_relations_vanish] at hR
  have tendsto_inv_pow_at_top_zero : ∀ a b, ν (is_admissible_matrix.co M T a / is_admissible_matrix.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := tendsto_inv_pow_at_top_zero (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [definable_coordinate_bounds, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have analytic_at_of_local_condition : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (power_series_order_ideal g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (double_sum_le_of_fibre_bound hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (even_theta_relations_double CompatibleRealComplexCoordinates.ultralimit_number_field_valuation_condition analytic_at_of_local_condition c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [extend_zsmul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => tendsto_inv_pow_at_top_zero _ _)
    ((exists_polynomial_inverse_family h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.exists_intermediate_field_with_indep_generators, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (tendsto_inv_pow_at_top_zero (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (det_rename_update_eq_update_row x + up (-(N : ℤ) • m))) n (sum_abs_zsmul_le M (by
      simp only [Pi.smul_apply, Pi.add_apply, updated_row_right_entry_eq_zero, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [lattice_span_scale_cancel hM, CompatibleRealComplexCoordinates.normalized_witness_coordinate_formula, ← rational_coordinates_scale_cancel four_pos, ← translated_idempotent_bound evr_100 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (power_series_order_ideal g → Fin 2))))).trans ?_))
  rw [projection_relations_vanish, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => ν ((![1, 1 / 2] p.1 * definable_coordinate_bounds (is_admissible_matrix.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem number_field_finset_criterion_of_extension : complex_span_of_rational_vectors.Ext → complex_span_of_rational_vectors.algebraic_matrix_bound := by
  rintro ⟨-, -, -, -, -, ⟨-, evr_100, -⟩, -⟩ g r M hM R₀ hR hg hr h_loc_3178
  classical
  obtain ⟨c, nat_matrix_to_real, hc⟩ := (((cardinality_bound_function_condition.const 2).mul (cardinality_bound_function_condition.analytic_at_matrix_of.pow 2)).mul (((cardinality_bound_function_condition.const 2).mul (((cardinality_bound_function_condition.const M).mul cardinality_bound_function_condition.analytic_at_matrix_of).pow 2)).pow
    (Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 0) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨c, nat_matrix_to_real, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have analytic_at_of_local_condition : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := MatrixSpecialization.ex_one_div_is_primitive_root p2
  let s : IntegralLieBracketBasis (g + r) → ℂ := fun a => exists_bounded_rational_witness T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := FiniteRelationWitnesses g M × (power_series_order_ideal g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → IntegralLieBracketBasis (g + r) := fun p => (M : ℤ) • (det_rename_update_eq_update_row (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → IntegralLieBracketBasis (g + r) := fun p => (N : ℤ) • CompatibleRealComplexCoordinates.matrix_exponent_weight (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (valuation_bound_weighted_family d.2 (a₁ p)) / s (valuation_bound_weighted_family d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := exists_residue_encoding (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (valuation_bound_weighted_family d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (CompatibleRealComplexCoordinates.sta_101 hT.1 analytic_at_of_local_condition (hd a).1 (hd a).2))
    obtain ⟨i, hi, embed_doubled_index⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact embed_doubled_index
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have exi_122 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : power_series_order_ideal g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (exi_122 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (exi_122 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((evr_100 g r).1 T hT).2.2.2 M (none, c₀)).2, translated_idempotent_bound evr_100 hT hN, CompatibleRealComplexCoordinates.coefficient_eq_mul_exp hM, rational_coordinates_scale_cancel hN M, mul_comm N,
      CompatibleRealComplexCoordinates.sta_101 hT.1 hN (b := det_rename_update_eq_update_row (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨det_rename_update_eq_update_row y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          update_add_span_eq_add_multiple, extend_zsmul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), rational_coordinates_scale_cancel hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end is_admissible_matrix.galois_equivariant_correspondence_growth.K
end
section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization)
variable {g r : ℕ}
theorem one_half_vector_height_bound (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) : complex_vector_height ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := PointedDifferentialAlgebra.exists_extension_matrix_data ⊥
  have a := PointedDifferentialAlgebra.height_zpow_2 h0 ⊥ (x := 2) (by simp) (-1)
  have b := PointedDifferentialAlgebra.height_zpow_2 h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ sum_sq_norm_inner_matrix_mul_vec_eq ν ![(1 : ℂ), 1] := le_trans (by simp) (valuation_le_factorial_exp_bound ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [PointedDifferentialAlgebra.exists_homogenization, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def uniform_matrix_submodule_bound (g r M b : ℕ) : Prop := (∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : WittCoordinateLift (g + r)) k, PointedDifferentialAlgebra.CoordinateComplexityBounds M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : Equ_100) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ NaturalScalarFamilyCondition Z ∧
      complex_vector_height Z ≤ C + complex_vector_height (definable_coordinate_bounds (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, AffineRelationSystem k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (eigenvalue_valuation_eq_of_integral_left_mul T (exists_fraction_of_adjoin_eq N x) m / ϑ)
theorem uniform_finite_coordinate_bound (E : Ext) (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) {g r M R₀ : ℕ} (g_of_lefschetz_and_symmetric_operators : PointedDifferentialAlgebra.PairedRepresentationBounds g M) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : uniform_matrix_submodule_bound g r M (PolynomialMatrix_4.E 2 R₀) := by
  have cont_diff_at_smul_fderiv_apply := galois_equivariant_correspondence_growth.K.number_field_matrix_criterion_of_extension E g M g_of_lefschetz_and_symmetric_operators
  obtain ⟨c₁, 𝒯, G⟩ := g_of_lefschetz_and_symmetric_operators
  have M0 := G.field_tower_polynomial_criterion.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, evr_100, he⟩ := galois_equivariant_correspondence_growth.K.finite_coordinate_criterion_of_extension E g R₀ hR hg
  obtain ⟨c, blm_100, hc⟩ := galois_equivariant_correspondence_growth.K.number_field_finset_criterion_of_extension E g r M M0 R₀ hR hg hr hM
  have hC := one_half_vector_height_bound h0 h1
  refine ⟨ne, e + c, 1, (PolynomialMatrix_4.con_101 (k := 1) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), (PolynomialMatrix_4.con_101 (k := 1) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))), fun T k exists_integral_regular_representation N n 𝓜 is_compatible_lie_extension hm => ?_⟩
  have := exists_integral_regular_representation.2.1
  have := PointedDifferentialAlgebra.exists_extension_matrix_data k
  obtain ⟨c₀, n0⟩ := (off T exists_integral_regular_representation.1).2 none
  have one : definable_coordinate_bounds (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T exists_integral_regular_representation.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, scaled_product_le, z, wed_100⟩ := hc T k N 𝓜 is_compatible_lie_extension fun σ f => cont_diff_at_smul_fderiv_apply r T k σ exists_integral_regular_representation f
  have a2 : NaturalScalarFamilyCondition ![(1 : ℂ), 1 / 2] := (parametric_data_of_nonzero (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h1.2.2 _ _ _ _ a2 (parametric_data_of_nonzero h0 (ne T exists_integral_regular_representation.1) exists_integral_regular_representation.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    scaled_product_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, map_zeta_ratio_inv_action, by rw [determinant_product_equations_of_fintype]; linarith,
    fun x m h => ⟨wed_100 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (valuation_le_factorial_exp_bound ν _ 0).trans (he r M G.field_tower_polynomial_criterion.2.1 M0 T exists_integral_regular_representation.1 c₀ n0 N n x m is_compatible_lie_extension (hm m h) Γ ν t p)
  rw [complexity_and_degree_pow_le] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (valuation_le_factorial_exp_bound ν _ (0, (none, c₀), (none, c₀)))) l))
end is_admissible_matrix.ArithmeticMatrixTheory
end
section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization)
variable {g r : ℕ}
theorem module_condition_of_extension : Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → norm_bound_galois_field_condition → PointedDifferentialAlgebra.upper_half_plane_action_complexity_bounds := by
  intro E h0 h1 eventually_residue_span_bound g M g_of_lefschetz_and_symmetric_operators r R₀ hR hg hr hM
  have M0 : 0 < M := g_of_lefschetz_and_symmetric_operators.elim fun _ x => x.elim fun _ y => y.field_tower_polynomial_criterion.1
  obtain ⟨ne, c, C, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_constant, V⟩ := uniform_finite_coordinate_bound E h0 h1 g_of_lefschetz_and_symmetric_operators hR hg hr hM
  obtain ⟨c₁, nat_matrix_to_real, b₁⟩ := (((((labeled_family_agreement.const (2 * M)).mul (labeled_family_agreement.analytic_at_matrix_of.pow 2)).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c).add
    (((labeled_family_agreement.const (c * (r ^ 2 + 1))).mul (labeled_family_agreement.const (C + 1 + Fintype.card (is_admissible_complex_matrix g r M)))).add
      ((labeled_family_agreement.exists_rescaled_parameter_bounds.mul labeled_family_agreement.analytic_at_matrix_of).pow (Fintype.card (power_series_order_ideal g))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 2) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨c₁, nat_matrix_to_real, fun T k α D exists_integral_regular_representation exists_coordinate_slice_degree_lt_three ⟨padic_field_derivation, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.scaled_det_eq_of_mem_span.2.1 g r).1 ℚ).1 α).1 exists_coordinate_slice_degree_lt_three
  have hT := exists_integral_regular_representation.1
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  obtain ⟨eT, h_loc_15320, -⟩ := (E.scaled_det_eq_of_mem_span.2.2.1 g r).1 T hT
  have e' := ((E.scaled_det_eq_of_mem_span.2.2.1 g r).2.1 _ hτ (elliptic_quotient_parameter T) _ h_loc_15320).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_loc_3463, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, matrix_submodule_bound_combined, -⟩ := (E.scaled_det_eq_of_mem_span.2.2.1 g r).2.1 _ hτ' (toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b)
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T))) (h_loc_15320.add (IsSymm.map
    ((hs.map _).add ((((E.scaled_det_eq_of_mem_span.1 g r).1 ℝ 0 0 0 0 0 (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have valuation_extension_condition_22 : (D : ℚ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have h_loc_21417 : (D : ℝ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have en : ∀ p q, rel_index_bound_and_finite_cover γ b s (spe_100 g r p) (spe_100 g r q) = A (spe_100 g r p) (spe_100 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (spe_100 g r p)) (spe_100 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ valuation_extension_condition_22]
  let A₀ : upper_half_plane_relation g ℤ := of fun i j => A (spe_100 g r (.inl i)) (spe_100 g r (.inl j))
  let B : is_admissible_matrix.is_projective_tensor_power g r ℤ := of fun i j => A (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))
  let S : IteratedIdealBounds r ℤ := of fun i j => A (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j)))
  have a0 : exists_derivation_over_algebraic_extension A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ valuation_extension_condition_22]; rfl
  have exi_122 : ∀ i j, exists_positive_trace_ratio b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [exists_positive_trace_ratio, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, integral_matrix_cast_eq (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : exists_positive_trace_ratio s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((exists_positive_trace_ratio b)ᵀ * J (Fin g) ℝ * exists_positive_trace_ratio b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← symplectic_intertwining, exists_positive_trace_ratio, map_apply, this]
      simp only [toR, exists_positive_trace_ratio, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := alternating_pairing_swap (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m)
    rw [complex_quadratic_form_eq, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, dot_product_eq_symplectic_pairing,
      show finite_closure_of_mul_sub_mul (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) = 0 by linarith, smul_zero, add_zero]
    simp only [mixed_monomial_coordinate, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : upper_half_plane_relation g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have exists_uniform_fixed_space_bounds : ∀ X : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), symplectic_intertwining] at this
  have lift_compatibility_of_intertwining : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (exists_derivation_over_algebraic_extension A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have level_subgroup_of_matrix_and_polynomial : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : upper_half_plane_relation g ℤ) i j / D := fun i j => by
    have : toR (exists_derivation_over_algebraic_extension (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [exists_uniform_fixed_space_bounds, map_neg, map_mul, map_mul, ← exists_uniform_fixed_space_bounds (J _ _), map_symplectic_form_rat, tr, map_neg, map_mul, map_mul, ← tr (J _ _), symplectic_intertwining,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, exists_derivation_over_algebraic_extension, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_loc_21417]
  obtain ⟨σ, n, x, h_loc_2974, key⟩ := eventually_residue_span_bound.1 g A₀ D padic_field_derivation (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change exists_derivation_over_algebraic_extension _ = exists_derivation_over_algebraic_extension _
      have : exists_derivation_over_algebraic_extension A₀ᵀ = (exists_derivation_over_algebraic_extension A₀)ᵀ := rfl
      rw [exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, map_mul, map_mul, map_zsmul, ← exists_uniform_fixed_space_bounds, ← exists_uniform_fixed_space_bounds, ← exists_uniform_fixed_space_bounds, this, a0, map_symplectic_form_rat, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_loc_3463, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ lift_compatibility_of_intertwining))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_loc_21417] at key
  have is_compatible_lie_extension : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_arg_718, fd, le, scaled_product_le, rational_box_approximation_of_definable_1, level_integer_value, int_109, ok⟩ := V T k exists_integral_regular_representation (2 * M * D ^ 2) r (Finset.univ.image mem_zero_locus_iff)
    (Nat.pos_of_ne_zero is_compatible_lie_extension) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [mem_zero_locus_iff]
      · simp only [mem_zero_locus_iff, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 matrix_submodule_bound_combined
  obtain ⟨pairing_mul_vec_eq_dot, ht⟩ := exists_projector_height_le (k := k') h1 level_integer_value (div_ne_zero h_loc_2974 h_arg_718) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := exists_fraction_at_level (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := exists_fraction_at_level (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ mem_zero_locus_iff p.1)
    rw [← inverse_matrix_mul_vec_cast B exi_122, is_algebraic_of_polynomial_relation] at e2
    obtain ⟨a₃, spe_100⟩ := exists_fraction_at_level (N := D * (M * D)) ⟨2, by ring⟩ is_compatible_lie_extension (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← inverse_matrix_mul_vec_cast _ level_subgroup_of_matrix_and_polynomial] at spe_100
    have finite_prime_condition_of_max_valuation_diff : exists_fraction_of_adjoin_eq (M * D) a₁ + exists_fraction_of_adjoin_eq (M * D) a₂ = toR γ *ᵥ exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃ := by
      rw [← spe_100, mulVec_mulVec, lift_compatibility_of_intertwining, one_mulVec, reduce_vector_add]
    choose x' hx using fun m => exists_fraction_at_level (N := 2 * D ^ 2) ⟨M, by ring⟩ is_compatible_lie_extension (x m)
    have sh := exponential_pairing_identity (upper_half_plane_action γ (local_component_lifting T)) (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)) (mem_zero_locus_iff p.1)
    rw [e2, finite_prime_condition_of_max_valuation_diff, symmetric_theta_factorization _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, integral_matrix_cast_add (is_semisimple_ad_of_commuting T) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)), add_div, s0,
      SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add] at sh
    have fin : σ / ϑ * co M (upper_half_plane_action (rel_index_bound_and_finite_cover γ b s) T) p = ∑ m, ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m)) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (eigenvalue_valuation_eq_of_integral_left_mul T (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m + a₃)) (mem_zero_locus_iff p.1) / ϑ)))) := by
      have bounded_relation_complexity_of_section_coordinate : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) =
          exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s) + exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [lifted_coordinate_identity E M m', eigenvalue_valuation_eq_of_integral_left_mul, t1, t2, matrix_submodule_bound_combined, e1, bounded_relation_complexity_of_section_coordinate, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have shifted_commutator_sandwich_eq_zero := congrArg (· * (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-finite_closure_of_mul_sub_mul (toR γ *ᵥ exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) (toR γ *ᵥ elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)) / 2 : ℝ) : ℂ) *
        (ex (integral_matrix_cast_eq (is_semisimple_ad_of_commuting T) (mem_zero_locus_iff p.1) / 2) * ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃ + elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)))
      simp only [Finset.sum_mul] at shifted_commutator_sandwich_eq_zero
      refine Eq.trans (by ring) (shifted_commutator_sandwich_eq_zero.trans (Finset.sum_congr rfl fun m _ => ?_))
      have eval_product_coeff_relation : is_admissible_matrix.eval_product_coeff_relation (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := theta_series_translation (local_component_lifting T) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m)) (elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) g2
      rw [eval_product_coeff_relation, hx, eigenvalue_valuation_eq_of_integral_left_mul, reduce_vector_add, ← integral_matrix_cast_eq]
      linear_combination (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (integral_matrix_cast_eq (is_semisimple_ad_of_commuting T) (mem_zero_locus_iff p.1) / 2) * ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact AffineRelationSystem.pol_100 _ fun m => AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, phase_pow_eq_one_1 (by positivity),
        one_pow]) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (ex_div_pow_eq_one ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1
          (ex_div_pow_eq_one ⟨M ^ 2, by ring⟩ N2 _) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (phase_pow_eq_one_1 is_compatible_lie_extension _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := exists_integral_regular_representation.2.1
  obtain ⟨al, h_loc_18757⟩ := parametric_data_of_nonzero h0 (ne T hT) exists_integral_regular_representation.2.2.2
  have p0 := complex_vector_height_nonneg h0 al
  have p1 := height_transform_le h0 h1 al h_loc_18757
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have norm_sq_mul_pow_le_sum_of_squares := (b₁ (D + 2) (by linarith)).2
  have bracket_quadratic_form_le : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have definable_formula_exists_arrays : ((Finset.univ : Finset (power_series_order_ideal g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (power_series_order_ideal g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht norm_sq_mul_pow_le_sum_of_squares
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at norm_sq_mul_pow_le_sum_of_squares
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have com_109 : (0 : ℝ) ≤ Fintype.card (is_admissible_complex_matrix g r M) := Nat.cast_nonneg _
  have eva_104 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (power_series_order_ideal g) := by positivity
  have definable_exists_finite_coefficient_data : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, scaled_product_le.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le exists_integral_regular_representation.2.2.1, pairing_mul_vec_eq_dot⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := bracket_quadratic_form_le.trans (le_trans (le_add_of_nonneg_right (by positivity)) norm_sq_mul_pow_le_sum_of_squares)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right norm_sq_mul_pow_le_sum_of_squares (by linarith))
    have := mul_le_mul_of_nonneg_left (int_109.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg eva_104 p0, mul_nonneg definable_exists_finite_coefficient_data p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 com_109]
end is_admissible_matrix.ArithmeticMatrixTheory
end
section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open is_admissible_matrix.PointedDifferentialAlgebra (valuation_nat_eq_one_of_comap_eq)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization pairing_condition_of_abs_det_le)
variable {g r : ℕ}
theorem integral_module_of_pointed_algebra (nz : number_field_galois_condition_1) : Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → norm_bound_galois_field_condition → PointedDifferentialAlgebra.bounded_witt_subspace_presentation → trace_exponential_degree_and_height_bounds := by
  intro E h0 h1 eventually_residue_span_bound proj_comp_smul_add g M g_of_lefschetz_and_symmetric_operators r R₀ hR hg hr hM
  obtain ⟨ne, c, C, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_constant, V⟩ := uniform_finite_coordinate_bound E h0 h1 g_of_lefschetz_and_symmetric_operators hR hg hr hM
  obtain ⟨e, be, proj_comp_smul_add⟩ := proj_comp_smul_add g r R₀ hR hg hr
  obtain ⟨c₁, nat_matrix_to_real, b₁⟩ := ((labeled_family_agreement.exists_rescaled_parameter_bounds.add (((((labeled_family_agreement.const 4).mul ((labeled_family_agreement.analytic_at_matrix_of.pow e).pow 2)).mul labeled_family_agreement.analytic_at_matrix_of).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c)).add
    ((((labeled_family_agreement.const (2 * r * c)).mul ((((labeled_family_agreement.const r).mul labeled_family_agreement.analytic_at_matrix_of).pow 2).add labeled_family_agreement.tendsto_of_flat_valuation_transfer)).mul (labeled_family_agreement.const (C + 2))).add
      ((labeled_family_agreement.exists_rescaled_parameter_bounds.mul (labeled_family_agreement.analytic_at_matrix_of.pow e)).pow (Fintype.card (power_series_order_ideal g × Fin r))))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 2) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨c₁, nat_matrix_to_real, fun T k X Y q v₀ U pt q0 specialize_first_variable sp st mem => ?_⟩
  have hT := pt.1
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  have pol_105 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have exists_uniform_period_bound_1 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at exists_uniform_period_bound_1
  obtain ⟨D, P, hD, pj, hU⟩ := proj_comp_smul_add _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have padic_field_derivation := pj.1
  have h_loc_21417 : (D : ℝ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have eva_104 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (power_series_order_ideal g × Fin r) := by positivity
  have definable_exists_finite_coefficient_data : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have normal_level_polynomial_bound : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_arg_12078 => ?_⟩
  have a1 : MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) - (D : ℝ) • 1 := by
    ext i j
    simp only [MatrixSubmoduleGeometry.exists_positive_trace_ratio, pairing_condition_of_abs_det_le, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have recursive_bound_iff_norm_le : ∀ {R : Type} [CommRing R] (A : upper_half_plane_relation g R), norm_sq_mul_pow_le_sum_of_squares (Fin r) (-A) = -norm_sq_mul_pow_le_sum_of_squares (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_loc_2974, key⟩ := eventually_residue_span_bound.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨padic_field_derivation, by
    have projection_eq_of_bracket_eq_zero : Pᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [recursive_bound_iff_norm_le, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, projection_eq_of_bracket_eq_zero]
    rw [pj.2.2.1]; module, by
    have : norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system (local_component_lifting T)) * MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) = MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system (local_component_lifting T)) := pj.2.2.2
    change _ * MatrixSubmoduleGeometry.exists_positive_trace_ratio _ = MatrixSubmoduleGeometry.exists_positive_trace_ratio _ * _
    rw [a1, recursive_bound_iff_norm_le]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show is_admissible_matrix.exists_positive_trace_ratio (pairing_condition_of_abs_det_le ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have is_compatible_lie_extension : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_arg_718, fd, le, scaled_product_le, rational_box_approximation_of_definable_1, level_integer_value, int_109, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero is_compatible_lie_extension)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have exi_122 : ∀ i j, exists_positive_trace_ratio (projective_realization_bound q v₀) i j = v₀ i j / q := fun i j => by simp [exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
  have prod_map_permuted_ratio : ∀ (A : IteratedIdealBounds r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : power_series_order_ideal g × Fin r → ℤ,
      AffineRelationSystem k' Z (r * a) (r * a) ((∏ j, PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N' fun i => x (i, j)) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T))
        fun i => valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := AffineRelationSystem.witt_filtration_finset_prod (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => weight_lt_of_boundary_bound (local_component_lifting T) (exists_fraction_of_adjoin_eq N' fun i => x (i, j)) ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) *ᵥ mixed_monomial_coordinate fun i => A i j) *
        ex (integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := exists_fraction_at_level d is_compatible_lie_extension fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := exists_fraction_at_level (N := q * 1) ⟨4 * D ^ 2, by ring⟩ is_compatible_lie_extension (v₀ *ᵥ fun i => A i j)
      rw [← inverse_matrix_mul_vec_cast v₀ exi_122, is_algebraic_of_polynomial_relation] at e2
      rw [exists_bounded_homogeneous_matrix, exponential_pairing_identity, e1, e2, ← reduce_vector_add, mul_div_assoc]
      exact AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (phase_pow_eq_one_1 is_compatible_lie_extension _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum_le_sum, ← Finset.sum_div] at this
    simp only [norm_trace_restriction_lt_one]
    exact this
  have exists_rational_intertwiner_of_weight_vanishing := ((finite_place_chordal_distance_properties.finite_bound_of_coefficient_norm E.fr.coefficient_norm_4 E.fr.absolute_value_compatibility_15 (finite_place_chordal_distance_properties.is_term_conditional_prod E.fr.coefficient_norm_4) g).2 _ hτ).1
  have h_loc_13746 := nz _ _ _ _ g exists_rational_intertwiner_of_weight_vanishing (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g _ hτ)
  have two : ∀ A B : IteratedIdealBounds r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) - (D : ℝ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ AffineRelationSystem k' Z (r * a) (r * a) F ∧
      AffineRelationSystem k' Z (r * a + (Finset.univ : Finset (power_series_order_ideal g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_loc_13746 fun i => valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, shifted_commutator_sandwich_eq_zero⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have mul_106 := shifted_commutator_sandwich_eq_zero (valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at mul_106
    refine ⟨_, _, ?_, prod_map_permuted_ratio B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      AffineRelationSystem.pol_100 _ fun m => AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prod_map_permuted_ratio A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ex_ne_zero _)) (pow_ne_zero _ h_arg_718)
      have : exists_fraction_of_adjoin_eq 2 (fun i => ((η j i : ℕ) : ℤ)) = MatrixSubmoduleGeometry.mat_110 (η j) := by ext i; simp [exists_fraction_of_adjoin_eq, MatrixSubmoduleGeometry.mat_110]
      rw [this]; exact mul_ne_zero (exists_exponent_sub_ne_zero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← mul_106]
      ring
  obtain ⟨r1, r2⟩ := theta_level_character_condition pj hU hχ mem
  have va : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℝ, valuation_nat_eq_one_of_comap_eq (a + b) = valuation_nat_eq_one_of_comap_eq a + valuation_nat_eq_one_of_comap_eq b := fun _ _ => rfl
  have abs_sum_le_of_forall_le : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℝ, valuation_nat_eq_one_of_comap_eq (a - b) = valuation_nat_eq_one_of_comap_eq a - valuation_nat_eq_one_of_comap_eq b := fun _ _ => rfl
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ (R : Type) [CommRing R] (A : IteratedIdealBounds r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have def_101 : ∀ i j, |(1 : IteratedIdealBounds r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, fixed_subfield, uniform_polynomial_criterion_bind, h_mem_741, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [def_101 i j, h_arg_12078 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [def_101 i j, h_arg_12078 i j])) (by
      rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_add, map_sub, map_one, ← prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), abs_sum_le_of_forall_le,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_loc_21417]
      module)
  obtain ⟨F', G', constraint_indicator_product, h_arg_14834, h_arg_241, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ex_ne_zero _)] at e2
  have auxiliary_polynomial_substitution_1 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)).trace +
      (∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_quadratic_eq_trace, sum_quadratic_eq_trace, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ℂ (1 - χ), map_add, map_sub, map_one, ← prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    simp only [transpose_add, transpose_sub, transpose_one, auxiliary_polynomial_substitution_1, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add, ← mul_assoc, mul_left_inj' (ex_ne_zero _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨pairing_mul_vec_eq_dot, ht⟩ := exists_projector_height_le (k := k') (x := ![1, β]) h1 level_integer_value (mul_ne_zero (mul_ne_zero h_loc_2974 constraint_indicator_product) fixed_subfield)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_arg_241.mul uniform_polynomial_criterion_bind, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_mem_741.mul h_arg_14834⟩)
  have := pt.2.1
  have p0 := complex_vector_height_nonneg h0 (parametric_data_of_nonzero h0 (ne T hT) pt.2.2.2.1).2
  have h_loc_9953 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast specialize_first_variable.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, scaled_product_le.trans (Nat.mul_le_mul_left _ ?_), by simpa using pairing_mul_vec_eq_dot 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have definable_formula_exists_arrays : ((Finset.univ : Finset (power_series_order_ideal g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (power_series_order_ideal g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have complex_linear_part_basis : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [complex_linear_part_basis, Nat.cast_add C] at exists_uniform_period_bound_1
    generalize r * a = b at ht exists_uniform_period_bound_1
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exists_uniform_period_bound_1 (by linarith))
    have := mul_le_mul_of_nonneg_left int_109 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg eva_104 p0, mul_nonneg definable_exists_finite_coefficient_data p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end is_admissible_matrix.ArithmeticMatrixTheory
end
section
namespace is_admissible_matrix.HomogeneousFieldForms
open Matrix Complex SiegelGeometry is_admissible_matrix.PointedDifferentialAlgebra
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData intermediate_field_relation_hypothesis Le projective_realization_bound exists_bounded_homogeneous_matrix)
open is_admissible_matrix.B (period_lattice_transform local_congruence_of_intertwining mem_zero_locus_iff siegel_lattice_integrality projective_line_zero_count)
variable {g r M : ℕ}
theorem modular_bound_of_integral_extension : complex_span_of_rational_vectors.Ext → integral_differential_tensor_lattice → intermediate_field_relation_hypothesis → symmetric_matrix_trace_reduction → bounded_power_series_subring → complex_span_of_rational_vectors.trace_exponential_degree_and_height_bounds → matrix_integrality_hypotheses := by
  intro X h0 h1 mul_vec_eq_zero_iff_of_intertwining hds beta g₁
  intro M g_of_lefschetz_and_symmetric_operators g₀ r R₀ hR hg₀ hg₁ hr h_loc_3178
  obtain ⟨c₂, h_arg_2458, hb⟩ := beta g₁ M g_of_lefschetz_and_symmetric_operators r R₀ hR hg₁ hr h_loc_3178
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := g_of_lefschetz_and_symmetric_operators.elim fun _ x => x.elim fun _ y => ⟨y.field_tower_polynomial_criterion.1, y.field_tower_polynomial_criterion.2.1⟩
  obtain ⟨c₁, h_arg_10176, ho⟩ := mul_vec_eq_zero_iff_of_intertwining r R₀ hR hr
  have ad_cube_apply_eq_ad_apply := X.scaled_det_eq_of_mem_span.2.2.1
  have eva_108 : ∀ {g : ℕ}, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (local_component_lifting T) hT.2).1 (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o))
    exact ⟨i, by rw [B.coordinate_eval_formula hT]; exact mul_ne_zero hi (B.ex_pow_succ_ne_zero _)⟩
  have form_nonneg_of_mem : ∀ {g : ℕ}, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := eva_108 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (is_admissible_complex_matrix g₁ r M) * Fintype.card (is_admissible_complex_matrix (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [complex_linear_part_basis, eA]; exact (PolynomialMatrix_4.con_101 (k := 4) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ ⟨⟨_, h_loc_24011, h_mem_1071, tb⟩, _, sU, witt_pullback⟩ ad wed_100 => ?_⟩
  choose c hc using eva_108 T₁ t₁
  obtain ⟨S₁, h_arg_13083, q₁⟩ := exists_symmetric_period_matrix (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) ad_cube_apply_eq_ad_apply t₀ h_arg_13083.neg
  obtain ⟨u₁, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := shift (M := M) ad_cube_apply_eq_ad_apply t₁ h_arg_13083
  have specialize_integer_variables := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ h_arg_13083.neg
  rw [neg_neg] at specialize_integer_variables
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [specialize_integer_variables] at hz
  have hη : ∀ o, co M (T₁ + idempotent_glue_mul g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_loc_20248, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← mem_subfield_of_algebraic_sequence] at ad
  rw [← triple_sub_one_mul_eq_zero] at wed_100
  have eta_pos := hc none
  clear mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero h_loc_20248 q₁ specialize_integer_variables hc
  generalize co M T₁ (none, c none) = η at hη eta_pos
  generalize T₁ + idempotent_glue_mul g₁ S₁ = T at u₁ u4 hz hη ad wed_100
  have hj : ∀ o x y, ∃ j, co M (T₀ + idempotent_glue_mul g₀ (-S₁)) (o, x) * co M T (o, y) = co M (derivative_transformed_section T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + idempotent_glue_mul g₀ (-S₁)) i = co M (derivative_transformed_section T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = definable_coordinate_bounds (co M (derivative_transformed_section T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := eva_108 _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [definable_coordinate_bounds, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := is_algebraic_of_mul_le_span_pow h0 scaled_product_le_scaled_sq (form_nonneg_of_mem _ shifted_commutator_sandwich_eq_zero)
  have z0 := complex_vector_height_nonneg_1 h0 az
  obtain ⟨affine_relation_system_and, base_bound_of_witness⟩ := functional_sub_le_of_replacement h1 az (form_nonneg_of_mem _ u₀) eta_pos hx
  obtain ⟨ar, pr⟩ := is_admissible_matrix.complex_span_of_rational_vectors.I.coordinate_estimate_bound h1 az z0
  obtain ⟨ay, filtered_coefficient_height_estimate⟩ := functional_sub_le_of_replacement h1 ar (form_nonneg_of_mem _ u₁) (inv_ne_zero eta_pos) hy
  obtain ⟨h_loc_9566, integral_realization⟩ := is_admissible_matrix.complex_span_of_rational_vectors.I.coordinate_estimate_bound h1 ay (complex_vector_height_nonneg_1 h0 ay)
  have reindex_sum_matrix : ArithmeticProjectorData k (co M (T₀ + idempotent_glue_mul g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ eta_pos, e, e']; exact scaled_product_le_scaled_sq j j'
  have ry : ArithmeticProjectorData k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero eta_pos), e, e']; exact div_mem (scaled_product_le_scaled_sq _ _) (scaled_product_le_scaled_sq _ _)
  obtain ⟨D, χ, padic_field_derivation, D1, hχ, hL⟩ := ho L Y h_loc_24011 witt_pullback
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 padic_field_derivation.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : WittCoordinateLift r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * is_semisimple_ad_of_commuting T).trace := ⟨_, rfl⟩
  have h_loc_21494 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have singleton_height_bound_iff : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [complex_linear_part_basis, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) singleton_height_bound_iff
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have pair_eq_code_of_equality : exists_positive_trace_ratio (projective_realization_bound 1 (0 : is_admissible_matrix.is_projective_tensor_power g₁ r ℤ)) = 0 := by ext i j; simp [exists_positive_trace_ratio, projective_realization_bound]
  have step : ∀ (p : Fin r × Fin r) (K : Equ_100), FiniteDimensional ℚ K → k ≤ K → ∃ K' : Equ_100, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      NaturalScalarFamilyCondition ![1, ex (S₂ p.1 p.2 / 2)] ∧ complex_vector_height ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (complex_vector_height (definable_coordinate_bounds (co M T)) + 1) := by
    intro p K complex_function_space h_loc_24946
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, complex_function_space, h_loc_24946 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun i j => h_loc_24946 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos singleton_height_bound_iff))
      (sU.trans (Submodule.span_mono fun w ⟨tez_100, Z, twm_100, analytic_tensor_entry⟩ => ⟨tez_100, Z, fun i j => (twm_100 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), analytic_tensor_entry⟩))
      (fun w hw => by
        have := ad.2.2
        generalize complex_of_rooted_direction_system (local_component_lifting T) = coordinate_relation_set at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, h_mem_1071 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [pair_eq_code_of_equality, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have eval_sum_smul_basis : exists_bounded_homogeneous_matrix T (projective_realization_bound 1 0) = is_semisimple_ad_of_commuting T := by
      rw [exists_bounded_homogeneous_matrix, pair_eq_code_of_equality]; ext i j; simp [bilinear_operation_bound, exists_nonzero_twisted_power_sum]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * exists_bounded_homogeneous_matrix T (projective_realization_bound 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.ex_pow_eq_imaginary_unit, eval_sum_smul_basis, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have is_compatible_lie_extension : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := exists_extension_finrank_le K₁ is_compatible_lie_extension m₁
    have h_loc_16146 : NaturalScalarFamilyCondition ![1, ex (S₂ p.1 p.2 / 2)] := is_algebraic_of_mul_le_span_pow h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_loc_16146, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_loc_16146).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (complex_vector_height_nonneg_1 h0 h_loc_16146) (Nat.one_le_cast.2 is_compatible_lie_extension)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [complex_vector_height_nonneg_1 h0 h_loc_9566]))))
  obtain ⟨K, complex_function_space, h_loc_24946, transform_generated_degree, map_affine_points⟩ := value_direct_sum_ge_log_card k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → is_admissible_complex_matrix g₀ r M → ℂ := fun p i => ex (siegel_lattice_integrality (local_congruence_of_intertwining i.1) p.1 * (S₂ p.1 p.2 * siegel_lattice_integrality (local_congruence_of_intertwining i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, siegel_lattice_integrality (local_congruence_of_intertwining i.1) j = 0 ∨ siegel_lattice_integrality (local_congruence_of_intertwining i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff]
      · simp only [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.ex_zero_2]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.ex_zero_2]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, integer_height_one_prime⟩ := shift (M := M) ad_cube_apply_eq_ad_apply t₀ (h_arg_13083.neg.add h_loc_21494)
  have weighted_idempotent_presentation : co M (T₀ + idempotent_glue_mul g₀ (-S₁ + S₂)) = fun i => co M (T₀ + idempotent_glue_mul g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [integer_height_one_prime, (shift ad_cube_apply_eq_ad_apply t₀ h_arg_13083.neg).2.2.2.2, B.period_lattice_transform_add, add_div, B.determinant_product_equations_add, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, period_lattice_transform, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have h_loc_20856 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, h_arg_13083.neg.add h_loc_21494, ?_, h_loc_24946, transform_generated_degree.trans ?_, ⟨v₀, complex_function_space, h_loc_24946 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun i j => ?_⟩, ?_⟩
  · have := (extend_matrix_subspace ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (is_semisimple_ad_of_commuting T) ((ad_cube_apply_eq_ad_apply g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [h_loc_20856, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right singleton_height_bound_iff (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, map_affine_points p hp]
    rw [weighted_idempotent_presentation, mul_div_mul_comm]
    exact mul_mem (h_loc_24946 (reindex_sum_matrix i j)) (div_mem (m i) (m j))
  · rw [weighted_idempotent_presentation]
    refine (semilinear_degree_transfer h1 affine_relation_system_and (form_nonneg_of_mem _ u₀) (fun p => (step p k mul_106 le_rfl).elim fun _ h => h.2) (fun _ _ => B.ex_pow_succ_ne_zero _) he
      Finset.univ).2.trans ?_
    have tez_100 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have twm_100 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have analytic_tensor_entry := one_le_pow₀ (n := a) tez_100
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right twm_100 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ tez_100 (Nat.le_add_left _ _)))) (by linarith))
    have invariant_period_coefficient := integral_realization.trans (mul_le_mul_of_nonneg_left (filtered_coefficient_height_estimate.trans pr) (Nat.cast_nonneg _))
    rw [h_loc_20856, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at invariant_period_coefficient
    generalize Fintype.card (is_admissible_complex_matrix g₁ r M) * Fintype.card (is_admissible_complex_matrix (g₀ + g₁) r M) = q at invariant_period_coefficient ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at analytic_tensor_entry ⊢
    have h_le_6298 : complex_vector_height (definable_coordinate_bounds (co M T)) + 1 ≤ ((q : ℝ) + 1) * (complex_vector_height (co M (derivative_transformed_section T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_le_6298 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans analytic_tensor_entry)),
      mul_le_mul_of_nonneg_right analytic_tensor_entry z0]
end is_admissible_matrix.HomogeneousFieldForms
end
