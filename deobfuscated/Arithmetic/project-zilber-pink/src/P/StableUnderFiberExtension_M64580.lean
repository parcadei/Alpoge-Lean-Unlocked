import P.EventuallyScaleEstimateOfLiftAndShadow_M84734
import P.IsHypersurfacePresentation_M66711
import P.ExistsSymplecticActionWithShift_M15912
import P.LatticeSpanValuationBound_M83763

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
variable {g r M : ℕ}

@[simp] theorem idempotent_coordinate_left (η : IntegralLieBracketBasis g) (i : Fin g) : det_rename_update_eq_update_row (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [det_rename_update_eq_update_row, spe_100]
@[simp] theorem idempotent_coordinate_right (η : IntegralLieBracketBasis g) (i : Fin g) : det_rename_update_eq_update_row (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [det_rename_update_eq_update_row, spe_100]
@[simp] theorem idempotent_extra_coordinate_zero (η : IntegralLieBracketBasis g) (i : Fin r) : det_rename_update_eq_update_row η (.inl (Fin.natAdd g i)) = 0 := by simp [det_rename_update_eq_update_row, spe_100]
@[simp] theorem updated_row_right_entry_eq_zero (η : IntegralLieBracketBasis g) (i : Fin r) : det_rename_update_eq_update_row η (.inr (Fin.natAdd g i)) = 0 := by simp [det_rename_update_eq_update_row, spe_100]
theorem rational_vector_condition_add_1 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem ext_of_block_eq {α : Type} {a b : power_series_order_ideal (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def extend_integral_presentation (r : ℕ) : IntegralLieBracketBasis g →ₗ[ℤ] IntegralLieBracketBasis (g + r) where
  toFun := det_rename_update_eq_update_row
  map_add' a b := ext_of_block_eq (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := ext_of_block_eq (by simp) (by simp) (by simp) (by simp)
theorem update_add_span_eq_add_multiple (a b : IntegralLieBracketBasis g) : det_rename_update_eq_update_row (r := r) (a + b) = det_rename_update_eq_update_row a + det_rename_update_eq_update_row b := (extend_integral_presentation r).map_add a b
theorem extend_zsmul (k : ℤ) (a : IntegralLieBracketBasis g) : det_rename_update_eq_update_row (r := r) (k • a) = k • det_rename_update_eq_update_row a := (extend_integral_presentation r).map_smul k a
def up (m : Fin r → ℤ) : IntegralLieBracketBasis (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def thi_100 (a : IntegralLieBracketBasis (g + r)) : IntegralLieBracketBasis g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem exists_sum_variables_mul (a : IntegralLieBracketBasis (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + det_rename_update_eq_update_row (thi_100 a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  ext_of_block_eq (by simp [up, thi_100, low, Pi.single_apply, rational_vector_condition_add_1]) (by simp [up, thi_100, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem up_sum_smul (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  ext_of_block_eq (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def stable_under_fiber_extension (o : analytic_index_space r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem weighted_presentation_cancel (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (o : analytic_index_space r) (c : FiniteRelationWitnesses g M) :
    lattice_span_locus_mono (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (stable_under_fiber_extension o) + (4 * L : ℤ) • det_rename_update_eq_update_row fun i => ((c i : ℕ) : ℤ)) =
      F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [lattice_span_locus_mono, F.exists_intermediate_field_with_indep_generators, is_admissible_matrix.co.eq_1 M T (o, c)]
  congr 2
  refine ext_of_block_eq (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, stable_under_fiber_extension]
    | some p =>
      simp only [up, stable_under_fiber_extension, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, updated_row_right_entry_eq_zero, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem lattice_span_scale_cancel {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (a : IntegralLieBracketBasis (g + r)) :
    lattice_span_locus_mono (q * L) c₀ T ((q : ℤ) • a) = lattice_span_locus_mono L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [lattice_span_locus_mono, lattice_span_locus_mono]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem even_theta_mul_const {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F} (S : ExtendedEvenThetaRelations h ζ u) {c : F} (c0 : c ≠ 0) :
    ExtendedEvenThetaRelations h ζ fun a => c * u a :=
  ⟨ArithmeticMatrixTheory.rational_witness_smul S.pure c, fun a => by rw [S.even], fun a n => by rw [S.eve_101, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.riemann_theta_addition a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem even_theta_relations_double (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) {L : ℕ} (hL : 0 < L) (c₀ : FiniteRelationWitnesses g M) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (n0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) : ExtendedEvenThetaRelations (2 * (L : ℤ)) (not_mem_of_residue_relations (2 * L)) (lattice_span_locus_mono L c₀ T) := by
  have S := auxiliary_polynomial_substitution_1 g r (2 * L) (by omega) T hT
  have e : lattice_span_locus_mono L c₀ T = fun a => (is_admissible_matrix.co M T (none, c₀))⁻¹ * exists_bounded_rational_witness T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [lattice_span_locus_mono, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact even_theta_mul_const S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F}
theorem theta_translate_low (S : ExtendedEvenThetaRelations h ζ u) (j : Fin r) (k : ℤ) (a : IntegralLieBracketBasis (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * map_aeval_eq_zero_of_ker_le (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * map_aeval_eq_zero_of_ker_le (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.normalized_inverse_data_add_1]
      congr 2; rw [ArithmeticMatrixTheory.linearized_chart_add_right, ArithmeticMatrixTheory.chart_pairing_zsmul_right, ArithmeticMatrixTheory.linearized_chart_self]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.normalized_inverse_data_add_1, ArithmeticMatrixTheory.linearized_chart_add_right, ArithmeticMatrixTheory.chart_pairing_zsmul_right, ArithmeticMatrixTheory.linearized_chart_self, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem exists_phase_of_lattice_shift (S : ExtendedEvenThetaRelations h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : IntegralLieBracketBasis (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, theta_translate_low S, hn, ← mul_assoc, ← S.pure.normalized_inverse_data_add_1,
      mul_assoc d, ← mul_add]⟩
end

theorem exists_uniform_coefficient_exponent (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : monomial_parameter_count_condition) : ∃ e : ℕ, ∀ g r M (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, lattice_span_locus_mono (M * L) c₀ T a ∈ A) →
    (∀ k, not_mem_of_residue_relations (2 * (M * L)) k ∈ A ∧ ν (not_mem_of_residue_relations (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (power_series_order_ideal g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : IntegralLieBracketBasis (g + r), ∃ m : IntegralLieBracketBasis g, ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) ≠ 0) →
    (∀ c, ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) ≤ B) →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (a : IntegralLieBracketBasis (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (lattice_span_locus_mono (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : IntegralLieBracketBasis g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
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

theorem matrix_mul_cancel_of_mul_eq_one {l : ℕ} (hl : 0 < l) (k : ℤ) : not_mem_of_residue_relations (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [MatrixSpecialization.residue_factor_eq_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (MatrixSpecialization.ex_one_div_is_primitive_root (by positivity)).pow_eq_one, _root_.one_zpow]

theorem exists_uniform_exponent_for_matrix_coefficients (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : monomial_parameter_count_condition) : ∃ e : ℕ, ∀ g r M (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) ≤ B) →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (a : IntegralLieBracketBasis (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (lattice_span_locus_mono (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : IntegralLieBracketBasis g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (lattice_span_locus_mono (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := by
  obtain ⟨e, h⟩ := exists_uniform_coefficient_exponent auxiliary_polynomial_substitution_1 tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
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

theorem sum_abs_zsmul_le {a : IntegralLieBracketBasis (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem valuation_group_of_count_bound (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : monomial_parameter_count_condition) : lattice_span_valuation_bound := by
  obtain ⟨e, h⟩ := exists_uniform_exponent_for_matrix_coefficients auxiliary_polynomial_substitution_1 tr
  refine ⟨e, fun g r M c₀ h_le_83 hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ h_le_83) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (sum_abs_zsmul_le M ha)).1
  rwa [lattice_span_scale_cancel hM, v2, inv_one, one_pow, mul_one] at this

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
